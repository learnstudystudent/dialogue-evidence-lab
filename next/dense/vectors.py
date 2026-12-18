"""Create local MD2D passage and visible prefix matrices. Does not inspect reference labels."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache
import sys

import numpy as np

from encoder import CACHE, HERE, Encoder, digest, matrix
from fetch import fetch

sys.dont_write_bytecode=True
sys.path.insert(0,str(HERE.parent/"decision"))
import retrieve as md

PROTOCOL_SHA="343c90abea19586e47c714e902844906ad03540a9ae331436024a3fdbc1447c8"


@dataclass
class Queries:
    utterances:list
    concatenations:list
    # Each entry is a chat number, index within the chat, and IDs for all visible utterances.
    prefixes:list


def visible_queries(streams):
    utterance_ids={}
    conversations=[]
    prefixes=[]
    for d,stream in enumerate(streams):
        ids=[]
        lines=[]
        for i,(role,text) in enumerate(stream):
            assert role in ("user","agent")
            ids.append(utterance_ids.setdefault(text,len(utterance_ids)))
            lines.append(f"{role}: {text}")
            if role=="user":
                prefixes.append((d,i,tuple(ids)))
                conversations.append("\n".join(lines))
    # Encode only sentences that were visible for at least one query.
    used=sorted({u for _,_,ids in prefixes for u in ids})
    remap={old:new for new,old in enumerate(used)}
    by_id=list(utterance_ids)
    prefixes=[(d,i,tuple(remap[u] for u in ids)) for d,i,ids in prefixes]
    return Queries([by_id[u] for u in used],conversations,prefixes)


def load(download=False):
    if digest(HERE/"PROTOCOL.md")!=PROTOCOL_SHA:
        raise ValueError("Frozen protocol changed")
    md.CACHE=CACHE/"md2d"
    documents=md.data("doc",download)["doc_data"]
    discussions=md.data("dial_validation",download)["dial_data"]
    assert set(documents)==set(discussions)
    entries=sorted(md.md2d_entries(documents))
    index=md.Index(entries)
    assert index.n==35659 and index.keys==tuple(x[0] for x in entries)
    passages=[title+" "+body for _,_,title,body in entries]
    dialogs=[(domain,d["turns"]) for domain in sorted(discussions) for d in discussions[domain]]
    streams=(((t["role"],t["utterance"]) for t in turns) for _,turns in dialogs)
    return index,passages,dialogs,visible_queries(streams)


def matrices(passages,queries,device="auto",refresh=False):
    @lru_cache(maxsize=1)
    def model():
        e=Encoder(device)
        print(e.environment,flush=True)
        return e
    summary={"model_sha256":fetch()}
    stored={}
    for name,texts,kind,tail in (
            ("passages",passages,"passage",False),
            ("utterances",queries.utterances,"query",False),
            ("concatenations",queries.concatenations,"query",True)):
        x,record=matrix(name,texts,kind,tail,model,refresh)
        stored[name]=x
        summary[name]=record
        print(name,record["stats"],flush=True)
    return stored,summary


def query_vectors(queries,vectors):
    utterances=vectors["utterances"].astype(np.float64)
    current,history=[],[]
    for _,_,ids in queries.prefixes:
        current.append(utterances[ids[-1]])
        running=np.zeros(utterances.shape[1],dtype=np.float64)
        for u in ids:
            running=.5*running+utterances[u]
        history.append(running)
    return {"E.A":np.array(current),"E.B":np.array(history),
            "E.C":vectors["concatenations"].astype(np.float64)}


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--refresh",action="store_true")
    p.add_argument("--download",action="store_true")
    p.add_argument("--device",default="auto",choices=["auto","cpu","cuda"])
    args=p.parse_args()
    if not __debug__:
        raise RuntimeError("Keep assertions enabled.")
    fetch(args.download)
    idx,texts,_,queries=load(args.download)
    array,stats=matrices(texts,queries,args.device,args.refresh)
    query=query_vectors(queries,array)
    assert all(v.shape==(len(queries.prefixes),384) and np.isfinite(v).all() for v in query.values())
    print(f"{idx.n} passages and {len(queries.prefixes)} visible user turns verified.")
