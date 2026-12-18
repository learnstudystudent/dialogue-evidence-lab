"""Pinned visible inputs and model vectors. Does not read labels or prior evidence."""
from __future__ import annotations
from functools import lru_cache
import sys
from time import perf_counter
import numpy as np
from source import ROOT,HERE,CACHE,verified,library,order,contexts
import lock

sys.path.insert(0,str(ROOT/"fusion_transfer"))
import run_transfer as ft

encoder=ft.encoder
encoder.CACHE=CACHE
split=ft.source.qa.split
md=ft.source


def visible():
    ctx=contexts(verified("dev.json"))
    raw=verified("bm25_dev.json")
    catalog,first=library(raw,ctx)
    assert (len(ctx),len(catalog),sum(i==1 for i in first.values()))==(502,22193,8546)
    return ctx,catalog,first


def segment(body):
    pieces=[]
    pos=0
    for start,stop in split(body,False):
        assert pos<=start<stop<=len(body) and not body[pos:start].strip()
        pieces.append(body[start:stop])
        pos=stop
    assert pieces and not body[pos:].strip()
    return tuple(pieces)


def sentence_rows(catalog):
    docs=sorted(catalog,key=order)
    entries=[]
    for pid in docs:
        heading,raw=catalog[pid]
        for j,text in enumerate(segment(raw)):
            entries.append(((pid,j),j,heading,text))
    # Index sorts by the complete key. Preserve original article and numeric
    # paragraph order with integer ordinals rather than lexical comparison of ids.
    return docs,entries


def prepare(device="auto",refresh=False):
    lock.require()
    ctx,catalog,first=visible()
    docs,entries=sentence_rows(catalog)
    passages=[heading+" "+text for key,j,heading,text in entries]
    utterances=list(dict.fromkeys(s for texts in ctx.values() for s in texts))
    @lru_cache(None)
    def model():
        return encoder.Encoder(device)
    pv,mp=encoder.matrix("sentences",passages,"passage",False,model,refresh)
    qv,mq=encoder.matrix("turns",utterances,"query",False,model,refresh)
    assert len(passages)==len(pv) and len(qv)==len(utterances)
    print("E5 inputs",len(docs),len(pv),len(qv),flush=True)
    info={k:dict(signature=r["signature"],vector_sha256=r["vector_sha256"],
                 truncated=r["stats"]["truncated"]) for k,r in (("passages",mp),("utterances",mq))}
    return ctx,docs,entries,first,pv,dict(zip(utterances,qv.astype(np.float64))),info


class Active:
    """Search all sentences available by 'through'; other paragraphs do not exist here."""
    def __init__(self,docs,entries,first,vectors,through):
        active_docs=[p for p in docs if first[p]<=through]
        self.order={p:i for i,p in enumerate(active_docs)}
        rows=[]
        keep=[]
        for i,((pid,j),pos,heading,body) in enumerate(entries):
            if pid in self.order:
                rows.append(((self.order[pid],j),pos,heading,body))
                keep.append(i)
        self.index=md.Index(rows)
        self.vectors=vectors[keep].astype(np.float64)
        self.number={pid:tuple(self.index.docs[k]) for pid,k in self.order.items()}
        self.keys=tuple((active_docs[k],j) for k,j in self.index.keys)
        assert self.keys==tuple(entries[i][0] for i in keep)
        assert len(self.keys)==len(self.vectors) and len(self.number)==len(self.index.docs)
        assert all(self.keys[j]==(pid,i) for pid,seq in self.number.items() for i,j in enumerate(seq))
        self.info=dict(original_paragraphs=len(self.number),sentences=len(self.keys),
                       english_words=int(self.index.words.sum()),
                       articles=len({order(pid)[0] for pid in self.number}))


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--device",choices=["auto","cpu","cuda"],default="auto")
    parser.add_argument("--refresh",action="store_true")
    args=parser.parse_args()
    t0=perf_counter()
    inputs=prepare(args.device,args.refresh)
    print(inputs[-1],round(perf_counter()-t0,1))
