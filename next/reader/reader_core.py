"""Frozen extractive QA diagnostic. Only public data are read locally."""
from collections import Counter, deque
from hashlib import sha256
from importlib.metadata import version
from pathlib import Path
import json
import os
import re
import string
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CACHE = HERE/".cache"
NAMES = ("O.D","X.D","X.I","F")
TAGS = ("quac","coqa")
sys.path[:0] = [str(HERE),str(ROOT/"fusion_transfer")]


def sha(p):
    return sha256(p.read_bytes()).hexdigest()


def encode(x):
    return (json.dumps(x,ensure_ascii=True,separators=(",",":"))+"\n").encode("ascii")


def raw_texts(docs,bounds,ids):
    """ids are consecutive in the corpus' (document, sentence) order."""
    groups = []
    for i,j in ids:
        if groups and groups[-1][0]==i and groups[-1][2]+1==j:
            groups[-1][2] = j
        else:
            groups.append([i,j,j])
    return [docs[i][bounds[i][j][0]:bounds[i][k][1]] for i,j,k in groups]


def materialize(corp,ids):
    assert ids==sorted(set(ids)) and len(ids)<=10
    return raw_texts(corp.docs,corp.bounds,[corp.index.keys[i] for i in ids])


def windows(tok,question,parts):
    """Yield pair IDs, context start and per-BPE (run,start,end,absolute) offsets."""
    q = tok(question,add_special_tokens=False,verbose=False)["input_ids"]
    head = [tok.bos_token_id]+q[:96]+[tok.eos_token_id]*2
    room = 512-len(head)-1
    ids,offsets = [],[]
    for i,part in enumerate(parts):
        if i:
            ids.append(tok.eos_token_id)
            offsets.append(None)
        enc = tok(part,add_special_tokens=False,return_offsets_mapping=True,verbose=False)
        for v,(a,b) in zip(enc["input_ids"],enc["offset_mapping"],strict=True):
            pos = len(ids)
            ids.append(v)
            offsets.append((i,a,b,pos) if b>a and part[a:b].strip() else None)
    start = 0
    while start<len(ids):
        end = min(start+room,len(ids))
        yield head+ids[start:end]+[tok.eos_token_id],len(head),offsets[start:end],len(q)>96
        if end==len(ids):
            break
        start = end-63


def best_span(start,end,offsets):
    """Maximum over all spans with at most 64 tokens in a single text run."""
    choices = deque()
    best = None
    last = None
    for j,key in enumerate(offsets):
        if key is None:
            continue
        part,_,right,absolute = key
        if part!=last:
            choices.clear()
        last=part
        while choices and choices[0]<j-63:
            choices.popleft()
        while choices and start[choices[-1]]<start[j]:
            choices.pop()
        choices.append(j)
        i = choices[0]
        loc,left,_,first = offsets[i]
        assert loc==part and 0<right-left and j-i<64
        value = (float(start[i])+float(end[j]),-first,-absolute,part,left,right)
        if best is None or value>best:
            best = value
    return best


def normalize(text):
    low = text.lower().strip()
    s = low.translate(str.maketrans("","",string.punctuation))
    return " ".join(re.sub(r"\b(?:a|an|the)\b"," ",s).split()) or low


def metrics(answer,refs):
    v = normalize(answer)
    p = Counter(v.split())
    f = em = 0.0
    assert refs
    for ref in refs:
        text = normalize(ref)
        assert text
        q = Counter(text.split())
        f = max(f,2*(p&q).total()/(q.total()+p.total()))
        em = max(em,float(v==text))
    return f,em


def load_model(device):
    from reader_model import fetch, MODEL
    sig = fetch()
    os.environ.update(HF_HOME=str(CACHE/"hf"),TORCH_HOME=str(CACHE/"torch"),
                      CUDA_CACHE_PATH=str(CACHE/"cuda"),HF_HUB_OFFLINE="1",
                      TRANSFORMERS_OFFLINE="1",HF_HUB_DISABLE_TELEMETRY="1",
                      TOKENIZERS_PARALLELISM="false",HF_HUB_DISABLE_PROGRESS_BARS="1",
                      CUBLAS_WORKSPACE_CONFIG=":4096:8")
    import torch
    from safetensors.torch import load_file
    from transformers import RobertaTokenizer, RobertaConfig, RobertaForQuestionAnswering
    torch.use_deterministic_algorithms(True)
    torch.set_num_threads(4)
    torch.manual_seed(20261216)
    if hasattr(torch.backends,"fp32_precision"):
        torch.backends.fp32_precision="ieee"
        torch.backends.cuda.matmul.fp32_precision="ieee"
        torch.backends.cudnn.fp32_precision="ieee"
    else:
        torch.set_float32_matmul_precision("highest")
        torch.backends.cuda.matmul.allow_tf32=False
        torch.backends.cudnn.allow_tf32=False
    tok = RobertaTokenizer.from_pretrained(str(MODEL),local_files_only=True)
    cfg = RobertaConfig.from_pretrained(str(MODEL),local_files_only=True,attn_implementation="eager")
    model = RobertaForQuestionAnswering(cfg)
    state = load_file(str(MODEL/"model.safetensors"),device="cpu")
    buf = state.pop("roberta.embeddings.position_ids")
    origin = model.roberta.embeddings.position_ids
    assert torch.equal(buf,origin) and buf.dtype==origin.dtype
    if "roberta.embeddings.position_ids" in model.state_dict():
        state["roberta.embeddings.position_ids"]=buf
    model.load_state_dict(state,strict=True)
    assert tok.is_fast and len(tok)==50265 and (tok.bos_token_id,tok.pad_token_id,tok.eos_token_id)==(0,1,2)
    assert cfg.num_hidden_layers==12 and cfg.max_position_embeddings==514
    model = model.to(device,dtype=torch.float32).eval()
    env = dict(device=device,hardware=torch.cuda.get_device_name() if device.startswith("cuda") else "CPU",
               cuda=torch.version.cuda,precision="float32",tf32=False,attention="eager",weights=sig,
               python=sys.version.split()[0],**{k:version(k) for k in
               ("numpy","torch","transformers","safetensors","tokenizers")})
    return torch,tok,model,env


def infer(runtime,jobs):
    import numpy as np
    torch,tok,model,env = runtime
    device = env["device"]
    jobs.sort(key=lambda item:len(item[1]))
    with torch.inference_mode():
        for a in range(0,len(jobs),16):
            batch=jobs[a:a+16]
            width = 32*((max(len(u[1]) for u in batch)+31)//32)
            assert width<=512
            data = np.full((len(batch),width),tok.pad_token_id,dtype=np.int64)
            attn = np.zeros_like(data)
            for i,(_,tokens,_,_) in enumerate(batch):
                data[i,:len(tokens)]=tokens
                attn[i,:len(tokens)]=1
            inputs=torch.tensor(data,device=device)
            mask=torch.tensor(attn,device=device)
            out=model(input_ids=inputs,attention_mask=mask)
            left=out.start_logits.cpu().numpy()
            right=out.end_logits.cpu().numpy()
            assert np.isfinite(left).all() and np.isfinite(right).all()
            for i,(key,_,offset,positions) in enumerate(batch):
                v=best_span(left[i,offset:],right[i,offset:],positions)
                yield key,v


def read_batch(runtime,batch):
    jobs=[]
    table={}
    for k,(q,parts) in enumerate(batch):
        n=cut=size=0
        for tokens,off,metas,cut in windows(runtime[1],q,parts):
            n+=1
            size+=len(tokens)
            jobs.append((k,tokens,off,metas))
        table[k]=[None,n,int(cut),size]
    for k,winner in infer(runtime,jobs):
        if winner is not None and (table[k][0] is None or winner>table[k][0]):
            table[k][0]=winner
    result = []
    for k,(_,parts) in enumerate(batch):
        best,n,cut,size=table[k]
        pos = None
        if best is not None:
            r,a,b=best[3:]
            assert parts[r][a:b].strip()
            pos=[r,a,b]
        result.append([pos,n,cut,size])
    return result
