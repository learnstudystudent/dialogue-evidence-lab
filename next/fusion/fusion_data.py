"""Read-only source inputs. New vectors are written only in fusion/.cache."""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import sys

import numpy as np
from threadpoolctl import threadpool_limits

HERE=Path(__file__).resolve().parent
CACHE=HERE/".cache"
DECISION=HERE.parent/"decision"
DENSE=HERE.parent/"dense"
PROTOCOL="5032f280f4f7ad186ea3a483d81fb037409c77c56a3387a67acc49cc5ffcf083"
sys.dont_write_bytecode=True
sys.path.insert(0,str(DECISION))
sys.path.insert(0,str(DENSE))
import encoder
from vectors import visible_queries
import retrieve as md

encoder.CACHE=CACHE


def checked():
    if not __debug__ or encoder.digest(HERE/"PROTOCOL.md")!=PROTOCOL:
        raise RuntimeError("Protocol digest or Python assertion configuration differs")
    CACHE.mkdir(exist_ok=True)


def input_streams(split):
    checked()
    domains=md.data("dial_"+split)["dial_data"]
    names=sorted(domains)
    assert len(names)==4
    dialogs=[(name,d["turns"]) for name in names for d in domains[name]]
    queries=visible_queries((((t["role"],t["utterance"]) for t in turns) for _,turns in dialogs))
    return names,dialogs,queries


def load_matrix(name, texts, kind, path):
    record=json.loads((path/f"{name}.json").read_text(encoding="utf8"))
    assert record["signature"]==encoder.cache_signature(texts,kind,False)
    x=np.load(path/f"{name}.npy",allow_pickle=False)
    assert hashlib.sha256(x.tobytes()).hexdigest()==record["vector_sha256"]
    encoder.validate_vectors(x)
    return x


def prepare_vectors(device,refresh=False):
    _,_,queries=input_streams("train")
    vectors,manifest=encoder.matrix("train_utterances",queries.utterances,"query",False,
                                    lambda:encoder.Encoder(device),refresh)
    assert vectors.shape==(len(queries.utterances),384)
    print("Train prefixes",len(queries.prefixes),manifest["stats"],flush=True)


def load_index():
    checked()
    entries=sorted(md.md2d_entries(md.data("doc")["doc_data"]))
    idx=md.Index(entries)
    assert idx.n==35659 and idx.keys==tuple(e[0] for e in entries)
    titles=[t+" "+b for _,_,t,b in entries]
    passages=load_matrix("passages",titles,"passage",DENSE/".cache").astype(np.float64)
    return idx,passages


def dense_stream(split,queries,docs):
    if split=="train":
        u=load_matrix("train_utterances",queries.utterances,"query",CACHE)
    else:
        u=load_matrix("utterances",queries.utterances,"query",DENSE/".cache")
    u=u.astype(np.float64)
    with threadpool_limits(limits=4,user_api="blas"):
        for first in range(0,len(queries.prefixes),64):
            batch=queries.prefixes[first:first+64]
            sem=np.zeros((2*len(batch),u.shape[1]),dtype=np.float64)
            for j,(_,_,ids) in enumerate(batch):
                sem[2*j]=u[ids[-1]]
                for i in ids:
                    sem[2*j+1]*=.5
                    sem[2*j+1]+=u[i]
            values=sem@docs.T
            for j,(d,t,_) in enumerate(batch):
                yield d,t,values[2*j],values[2*j+1]


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--device",default="auto",choices=["auto","cpu","cuda"])
    parser.add_argument("--refresh",action="store_true")
    args=parser.parse_args()
    prepare_vectors(args.device,args.refresh)
