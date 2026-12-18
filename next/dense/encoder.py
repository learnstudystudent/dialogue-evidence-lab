"""Offline E5-small-v2. Inputs are plain text, prefixes are inserted exactly once."""
from __future__ import annotations

import hashlib
from importlib.metadata import version
import json
import os
from pathlib import Path
import sys

import numpy as np

from fetch import CACHE, HERE, MODEL, REVISION, fetch

DIM = 384
MAXLEN = 512


def digest(path):
    return hashlib.sha256(Path(path).read_bytes().replace(b"\r\n",b"\n")).hexdigest()


def cache_signature(texts, kind, tail):
    h = hashlib.sha256()
    for text in texts:
        data = text.encode("utf8")
        h.update(len(data).to_bytes(8,"little"))
        h.update(data)
    return dict(input_sha256=h.hexdigest(), kind=kind,tail=tail,count=len(texts),
                revision=REVISION,encoder_sha256_lf=digest(__file__))


def validate_vectors(array):
    if array.dtype!=np.float32 or array.ndim!=2 or array.shape[1]!=DIM or not np.isfinite(array).all():
        raise ValueError("Corrupt E5 vectors")
    error = float(np.max(np.abs(np.linalg.norm(array.astype(np.float64),axis=1)-1)))
    if error > 2e-5:
        raise ValueError(f"Embedding norm error {error}")
    return error


class Encoder:
    def __init__(self, device="auto"):
        self.manifest = fetch()
        for key,name in (("HF_HOME","hf"),("TORCH_HOME","torch"),("CUDA_CACHE_PATH","cuda")):
            os.environ[key]=str(CACHE/name)
        os.environ.update(HF_HUB_OFFLINE="1",TRANSFORMERS_OFFLINE="1",HF_HUB_DISABLE_TELEMETRY="1",
                          TOKENIZERS_PARALLELISM="false",HF_HUB_DISABLE_PROGRESS_BARS="1",
                          CUBLAS_WORKSPACE_CONFIG=":4096:8")
        import torch
        from safetensors.torch import load_file
        from transformers import AutoTokenizer, BertConfig, BertModel
        self.torch = torch
        if device=="auto":
            device = "cuda" if torch.cuda.is_available() else "cpu"
        self.device = device
        torch.set_num_threads(4)
        torch.use_deterministic_algorithms(True)
        if hasattr(torch.backends,"fp32_precision"):
            torch.backends.fp32_precision="ieee"
            torch.backends.cuda.matmul.fp32_precision="ieee"
            torch.backends.cudnn.fp32_precision="ieee"
        else:
            torch.set_float32_matmul_precision("highest")
            torch.backends.cuda.matmul.allow_tf32=False
            torch.backends.cudnn.allow_tf32=False
        self.tokenizer = AutoTokenizer.from_pretrained(
            str(MODEL),local_files_only=True,trust_remote_code=False,use_fast=True)
        config=BertConfig.from_pretrained(str(MODEL),local_files_only=True,attn_implementation="eager")
        self.model=BertModel(config)
        state=load_file(str(MODEL/"model.safetensors"),device="cpu")
        # This checkpoint stores a position buffer that current Transformers builds internally.
        # Compare it byte for byte, then require strict matching for every trainable tensor.
        positions=state.pop("embeddings.position_ids")
        buffer=self.model.embeddings.position_ids
        if not torch.equal(positions,buffer) or positions.dtype!=buffer.dtype:
            raise ValueError("Inconsistent E5 position IDs")
        if "embeddings.position_ids" in self.model.state_dict():
            state["embeddings.position_ids"]=positions
        self.model.load_state_dict(state,strict=True)
        self.model=self.model.to(device,dtype=torch.float32).eval()
        if (self.model.config.hidden_size!=DIM or self.model.config.num_hidden_layers!=12
                or self.model.config.max_position_embeddings!=MAXLEN or not self.tokenizer.is_fast):
            raise ValueError("Unexpected model architecture or tokenizer")
        self.environment = {
            "python":sys.version.split()[0],
            **{k:version(k) for k in ("numpy","torch","transformers","tokenizers","safetensors")},
            "device":device, "cuda":torch.version.cuda, "threads":torch.get_num_threads(),
            "device_name":torch.cuda.get_device_name() if device.startswith("cuda") else "CPU",
            "dtype":"float32", "attention":"eager", "tf32":False,
        }
        self.last_stats = {}

    def tokenize(self,texts,kind="query",tail=False):
        if kind not in ("query","passage") or (tail and kind!="query"):
            raise ValueError("kind is query or passage. Tail retention is query only.")
        prefix = kind+": "
        tokenizer = self.tokenizer
        prefix_ids = tokenizer(prefix,add_special_tokens=False)["input_ids"]
        rows = []
        lengths = []
        for first in range(0,len(texts),1024):
            batch = tokenizer([prefix+s for s in texts[first:first+1024]],
                              add_special_tokens=False,truncation=False,verbose=False)["input_ids"]
            for ids in batch:
                if ids[:len(prefix_ids)] != prefix_ids:
                    raise AssertionError("Prefix mismatch")
                lengths.append(2+len(ids))
                if len(ids)>MAXLEN-2:
                    ids = (prefix_ids+ids[-(MAXLEN-2-len(prefix_ids)):] if tail else ids[:MAXLEN-2])
                rows.append([tokenizer.cls_token_id]+ids+[tokenizer.sep_token_id])
        return rows, np.array(lengths,dtype=np.int64)

    def encode(self,texts,kind="query",tail=False):
        """Return one normalized float32 row per input string in original order."""
        torch = self.torch
        texts = list(texts)
        if not texts:
            self.last_stats={"count":0}
            return np.zeros((0,DIM),dtype=np.float32)
        unique = list(dict.fromkeys(texts))
        lookup = {s:i for i,s in enumerate(unique)}
        inverse = np.array([lookup[s] for s in texts])
        encoded,lengths = self.tokenize(unique,kind,tail)
        order = sorted(range(len(encoded)),key=lambda i:len(encoded[i]))
        output = np.zeros((len(unique),DIM),dtype=np.float32)
        left=0
        with torch.inference_mode():
            while left<len(order):
                right=min(len(order),left+96)
                while (right-left)*len(encoded[order[right-1]]) > 8192:
                    right-=1
                ids = order[left:right]
                width = len(encoded[ids[-1]])
                batch = np.full((len(ids),width),self.tokenizer.pad_token_id,dtype=np.int64)
                mask = np.zeros_like(batch)
                for row,i in enumerate(ids):
                    batch[row,:len(encoded[i])]=encoded[i]
                    mask[row,:len(encoded[i])]=1
                tx=torch.from_numpy(batch).to(self.device)
                attention=torch.from_numpy(mask).to(self.device)
                hidden=self.model(input_ids=tx,attention_mask=attention).last_hidden_state
                hidden=hidden.masked_fill(~attention[...,None].bool(),0.0)
                embedding=hidden.sum(dim=1)/attention.sum(dim=1,keepdim=True)
                embedding=torch.nn.functional.normalize(embedding,p=2,dim=1)
                output[ids]=embedding.cpu().numpy()
                left=right
        result=output[inverse]
        self.last_stats={"count":len(texts),"unique":len(unique),
                         "truncated":int((lengths[inverse]>MAXLEN).sum()),
                         "longest_before_truncation":int(lengths.max()),
                         "max_norm_error":validate_vectors(result)}
        return result


def matrix(name,texts,kind,tail,model_factory,refresh=False):
    """Numerical local cache. Text digests include order and lengths. No raw input is written."""
    vector_file = CACHE/(name+".npy")
    record_file = CACHE/(name+".json")
    signature = cache_signature(texts,kind,tail)
    if not refresh and vector_file.exists() and record_file.exists():
        record = json.loads(record_file.read_text(encoding="utf8"))
        if record["signature"] == signature:
            x=np.load(vector_file,allow_pickle=False)
            if hashlib.sha256(x.tobytes()).hexdigest()!=record["vector_sha256"]:
                raise ValueError(f"Corrupt cached matrix {name}")
            validate_vectors(x)
            return x,record
    model=model_factory()
    x=model.encode(texts,kind,tail)
    record={"signature":signature, "environment":model.environment, "stats":model.last_stats,
            "vector_sha256":hashlib.sha256(x.tobytes()).hexdigest()}
    CACHE.mkdir(parents=True,exist_ok=True)
    np.save(vector_file,x,allow_pickle=False)
    record_file.write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")
    return x,record


if __name__ == "__main__":
    engine=Encoder()
    print(engine.environment,flush=True)
    x=engine.encode(["How do I renew a library card?", "How do I renew a library card?"])
    docs=engine.encode(["To renew a library card, visit a branch.", "Jupiter has many moons."],"passage")
    assert np.array_equal(x[0],x[1]) and x[0]@docs[0]>x[0]@docs[1]
    print("Local embedding smoke check passed", engine.last_stats)
