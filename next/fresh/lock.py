"""Read-only validation of a locally frozen experiment. No fitting or scoring."""
from __future__ import annotations
from hashlib import sha256
from pathlib import Path
import json
import numpy as np
from source import HERE,ROOT,REMOTE,verified

SHARED = ["decision/retrieve.py","decision/packing.py","decision/evaluate.py",
          "fusion/features.py","fusion/fusion_data.py","use/trees.py",
          "dense/encoder.py","dense/fetch.py","quac/run.py",
          "fusion_transfer/run_transfer.py","cross_corpus/transfer.py",
          "fresh/PROTOCOL.md","fresh/source.py","fresh/lock.py"]


def digest(p):
    return sha256(p.read_bytes().replace(b"\r\n",b"\n")).hexdigest()


def node_hash(path):
    h=sha256()
    with np.load(path,allow_pickle=False) as z:
        for key in sorted(z.files):
            arr = z[key]
            h.update(json.dumps([key,arr.dtype.str,arr.shape]).encode())
            h.update(arr.tobytes())
    return h.hexdigest()


def current():
    heads={}
    for model in ("lexical","fusion"):
        for case in ("g","i"):
            name=f"{model}_{case}.npz"
            heads[name]=node_hash(ROOT/"use"/".cache"/name)
    p=ROOT/"dense"/".cache"/"e5-small-v2"
    keys=["config.json","model.safetensors","tokenizer.json","tokenizer_config.json",
          "vocab.txt","special_tokens_map.json"]
    return dict(protocol_and_sources={f:digest(ROOT/f) for f in SHARED},
                pretrained_sha256={k:sha256((p/k).read_bytes()).hexdigest() for k in keys},
                tree_arrays_sha256=heads,official_sha256={k:v[2] for k,v in REMOTE.items()})


def require():
    if not __debug__:
        raise RuntimeError("assertions required")
    checks=json.loads((HERE/"lock.json").read_bytes())
    if checks!=current():
        raise ValueError("Frozen files or parameters differ from lock.json. Stop before scoring.")
    return digest(HERE/"lock.json")


if __name__=="__main__":
    print("PASS",require())
