"""Full-corpus dense, sparse and RRF ranking. Accepts visible utterances only."""
from __future__ import annotations

import hashlib

import numpy as np
from threadpoolctl import threadpool_limits

from vectors import CACHE, digest, load, matrices, md, query_vectors

CENTER_NAMES=("BM.A","BM.B","E.A","E.B","E.C","H.A","H.B","H.C")
FUSION={"H.A":("BM.A","E.A"),"H.B":("BM.B","E.B"),"H.C":("BM.B","E.C")}
DEPTH=20
RANK_PATH=CACHE/"rankings.npz"


def stable_order(score):
    return np.argsort(-np.round(score,10),kind="stable")


def ranks_and_contributions(score):
    order=stable_order(score)
    weights=np.empty(len(order),dtype=float)
    weights[order]=1.0/(60+np.arange(1,len(order)+1))
    return order[:DEPTH],weights


def rank_one(source_scores):
    top={}
    reciprocal={}
    for name,s in source_scores.items():
        top[name],reciprocal[name]=ranks_and_contributions(s)
        assert top[name].tolist()==md.rank(s,k=DEPTH)
    for name,(left,right) in FUSION.items():
        s=reciprocal[left]+reciprocal[right]
        source_scores[name]=s
        top[name]=md.rank(s,k=DEPTH)
    ids=np.array([top[name] for name in CENTER_NAMES],dtype=np.int32)
    values=np.array([source_scores[name][top[name]] for name in CENTER_NAMES],dtype=np.float64)
    assert np.all(np.diff(np.round(values,10),axis=1)<=0)
    return ids,values


def compute(index,queries,mat):
    qvec=query_vectors(queries,mat)
    docs=np.ascontiguousarray(mat["passages"],dtype=np.float64)
    assert docs.shape==(index.n,384)
    m=len(queries.prefixes)
    ids=np.zeros((m,len(CENTER_NAMES),DEPTH),dtype=np.int32)
    scores=np.zeros_like(ids,dtype=np.float64)
    cursor=None
    prior=()
    h=np.zeros(index.n)
    with threadpool_limits(limits=4, user_api="blas"):
        for first in range(0,m,64):
            block={key:rows[first:first+64]@docs.T for key,rows in qvec.items()}
            for r,(d,i,seen) in enumerate(queries.prefixes[first:first+64]):
                if cursor!=d:
                    cursor=d
                    prior=()
                    h.fill(0)
                assert i+1==len(seen)>len(prior) and seen[:len(prior)]==prior
                for j in seen[len(prior):]:
                    a=index.score(queries.utterances[j])
                    h=.5*h+a
                prior=seen
                sparse={"BM.A":a,"BM.B":h}
                dense={key:values[r] for key,values in block.items()}
                ids[first+r],scores[first+r]=rank_one({**sparse,**dense})
            if first%1024==0:
                print("Ranked",min(first+64,m),"/",m,"visible user prefixes",flush=True)
    return ids,scores


def signature(summary):
    h=hashlib.sha256()
    for key in ("passages","utterances","concatenations"):
        h.update(summary[key]["vector_sha256"].encode())
        h.update(summary[key]["signature"]["input_sha256"].encode())
    for module in (__file__,md.__file__):
        h.update(digest(module).encode())
    return h.hexdigest()


def get_rankings(index, queries, mat, summary, cached=False):
    positions=np.array([(d,i) for d,i,_ in queries.prefixes],dtype=np.int32)
    sig=signature(summary)
    if cached:
        with np.load(RANK_PATH,allow_pickle=False) as z:
            assert str(z["signature"])==sig and tuple(z["names"])==CENTER_NAMES
            assert (positions==z["chat_turn"]).all()
            ids,scores=z["ids"],z["scores"]
            assert hashlib.sha256(ids.tobytes()+scores.tobytes()).hexdigest()==str(z["digest"])
    else:
        ids,scores=compute(index,queries,mat)
        checksum=hashlib.sha256(ids.tobytes()+scores.tobytes()).hexdigest()
        np.savez(RANK_PATH,ids=ids,scores=scores,names=np.array(CENTER_NAMES),
                 chat_turn=positions,signature=sig,digest=checksum)
    assert ids.shape==scores.shape==(len(queries.prefixes),len(CENTER_NAMES),DEPTH)
    assert ids.min()>=0 and ids.max()<index.n and np.isfinite(scores).all()
    assert (np.diff(np.sort(ids,axis=2),axis=2)>0).all()
    return ids,scores


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with all checks enabled.")
    idx,passages,_,visible=load()
    mat,info=matrices(passages,visible)
    top,values=get_rankings(idx,visible,mat,info)
    print("Verified",top.shape,hashlib.sha256(top.tobytes()).hexdigest())
