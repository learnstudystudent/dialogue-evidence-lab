"""Frozen scores, common paragraph sets and exact bid construction."""
from __future__ import annotations
from pathlib import Path
import sys
import numpy as np
from whole import pack

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/"fresh"))
import lock
import inputs
from inputs import ft,Active
from source import verified
import predict as prior
import experiment as old_eval
import retrieve

DIGEST={
    "passage/PROTOCOL.md":"e85fa9e97b2dcd850d9cc839c88fce08c643211ef3f7cd79988a807dc8a3bb46",
    "fresh/inputs.py":"7b92e1c3bb732e30178960e5dbc90fd1393da1e4ae8b7fafba664607b1967113",
    "fresh/predict.py":"582f26c40ed93b2213d4d73aa2c5c0e651dae1f0ce09a9339f7849e1396b140a",
    "fresh/experiment.py":"0811b78f164af2144c0b04c526dbe5bbd659dd624c10f133dc8c8a5de7669257",
    "fresh/lock.json":"2a7065972b656f5fecd981f6c8be63ea58b9d79338c73a3e7a323e33de3e27ce",
    "fresh/results.json":"187d30fc8d13353015ec5613c32c6dd11a4c9e2af1c1d883cd187ab0ac934b5f",
}
NEW=["P.XG","P.XI","P.OG","P.OI","Oonly.G","P.Bmax","P.Bsum",
     "Full.XG","Full.XI","Full.OG","All.Bmax","All.Bsum"]
NAMES=["X.D","X.I","X.G","O.D","F","B5"]+NEW


def check_lock():
    lock.require()
    assert all(lock.digest(ROOT/n)==h for n,h in DIGEST.items())


class ParagraphExpansion:
    """Return every sentence in each designated anchored paragraph.

    The original baseline windows, query scores and corpus are unchanged.
    A batch contains whole paragraphs so features never join different IDs.
    """
    def __init__(self,index,allowed):
        self.base=index
        self.allowed=allowed

    def __getattr__(self,key):
        return getattr(self.base,key)

    def offset(self,center,offsets):
        if tuple(offsets)!=tuple(range(-2,7)):
            raise ValueError("Unexpected feature expansion")
        d=self.base.doc[center]
        return self.base.docs[d] if d in self.allowed else ()


def state(lib,texts,vectors):
    model=ft.Context(lib.index)
    memory=np.zeros(lib.vectors.shape[1])
    for i,t in enumerate(texts):
        memory*=.5
        memory+=vectors[t]
        score=lib.index.score(t)
        model.round+=1
        model.h+=score
        model.b*=.5
        model.b+=score
        if i%2:
            model.r=score
            model.rlen=len(retrieve.tokens(t))
    model.supply_semantic_queries(*np.vstack((vectors[t],memory))@lib.vectors.T)
    return model,score,len(retrieve.tokens(t))


def per_group(info,trees):
    x=info["x"]
    single=x[:,0]==1
    return (trees[1][0].score(x),trees[1][1].score(x[single]),
            trees[0][0].score(x[:,:79]),trees[0][1].score(x[single,:79]))


def grouped(info,idx,values):
    ids=info["ids"]
    bygroup=idx.doc[ids[info["rows"][:,1]]]
    byitem=idx.doc[ids]
    all_scores=[]
    for j,s in enumerate(values):
        sums=np.zeros(len(idx.docs),dtype=np.int64)
        np.add.at(sums,bygroup if j%2==0 else byitem,s)
        assert sums.sum()==s.sum()
        all_scores.append(sums)
    return all_scores


def fill(ctx,request,length,tree,docs,old_info,scores):
    idx=ctx.index
    feasible=sorted(int(d) for d in docs if idx.sizes[d]<=10)
    sums=np.zeros((3,len(idx.docs)),dtype=np.int64)
    # Re-evaluate complete paragraphs with a fixed global state and all peaks.
    # Compare every original group within each eligible paragraph for roundoff.
    original={}
    delta=0
    checked=0
    for h,(lo,hi) in enumerate(old_info["rows"]):
        a,b=map(int,old_info["ids"][[lo,hi]])
        if idx.sizes[idx.doc[a]]<=10:
            original[(a,b)]=int(scores[0][h])
    for j in range(0,len(feasible),16):
        block=set(feasible[j:j+16])
        ctx.index=ParagraphExpansion(idx,block)
        try:
            full=ctx.predict(request,length)[1]
        finally:
            ctx.index=idx
        assert set(full["ids"])=={i for d in block for i in idx.docs[d]}
        assert len(full["rows"])==sum(min(i+1,3) for d in block for i in range(len(idx.docs[d])))
        complete_scores=per_group(full,tree)
        sums+=np.asarray(grouped(full,idx,complete_scores)[:3])
        for h,(lo,hi) in enumerate(full["rows"]):
            a,b=map(int,full["ids"][[lo,hi]])
            if (a,b) in original:
                checked+=1
                delta+=int(original[(a,b)]!=complete_scores[0][h])
    assert checked==len(original)
    return sums,(checked,delta)


class Bids:
    def __init__(self,lib):
        idx=lib.index
        self.lib=lib
        self.ids=list(lib.number)
        self.start=np.array([int(seq[0]) for seq in idx.docs])
        self.all=np.arange(len(idx.docs))
        self.size=idx.sizes
        self.words=np.add.reduceat(idx.words,self.start)
        assert np.array_equal(np.concatenate(idx.docs),np.arange(idx.n))
        assert self.words.sum()==idx.words.sum() and sum(self.size)==idx.n

    def score(self,texts,vectors,trees):
        idx=self.lib.index
        ctx,a,q=state(self.lib,texts,vectors)
        old,new=ctx.predict(a,q)
        old["x"]=old["x"][:,:79]
        assert old["cap"]==new["cap"]
        o=np.unique(idx.doc[old["ids"]])
        x=np.unique(idx.doc[new["ids"]])
        assert set(o)<=set(x)
        # Candidate ids are frozen before any paragraph is selected.
        score_list=per_group(new,trees)
        xg,xi,og,oi=grouped(new,idx,score_list)
        (oo,)=grouped(old,idx,[trees[0][0].score(old["x"])])
        (fg,fi,fo),numeric=fill(ctx,a,q,trees,x,new,score_list)
        maximum=np.maximum.reduceat(ctx.b,self.start)
        total=np.add.reduceat(ctx.b,self.start)
        bmax,bsum=[np.floor(v*10**9+.5).astype(np.int64) for v in (maximum,total)]
        weights=dict(zip(NEW,(xg,xi,og,oi,oo,bmax,bsum,fg,fi,fo,bmax,bsum)))
        results=[]
        frozen=prior.decode(self.lib,(old,new),trees)
        for row in frozen:
            choices=dict()
            spent=dict()
            for method in NEW:
                pool=self.all if method.startswith("All.") else (o if method=="Oonly.G" else x)
                chosen,_=pack(self.size[pool],self.words[pool],weights[method][pool],row.limit)
                kept=pool[chosen]
                items=frozenset(self.lib.keys[s] for d in kept for s in idx.docs[d])
                assert len(items)==sum(self.size[kept])<=10
                spend=int(sum(self.words[kept]))
                assert row.limit is None or spend<=row.limit
                choices[method]=items
                spent[method]=spend
            for method in NAMES:
                if method in prior.NAMES:
                    i=prior.NAMES.index(method)
                    choices[method]=row.selections[i]
                    spent[method]=row.costs[i]
            touched=frozenset(self.ids[d] for d in x)
            assert touched=={p for p,j in row.pools[1]}
            assert all(all(p in touched for p,j in choices[name]) for name in NEW if not name.startswith("All."))
            results.append((choices,spent,row))
        return results,numeric
