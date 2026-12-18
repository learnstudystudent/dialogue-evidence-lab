"""Exact whole-paragraph packing with a sentence count and optional word budget."""
from __future__ import annotations
from numba import njit
import numpy as np


@njit
def _solve(a,w,v,k,cap,limited):
    # When unlimited, spend has a single DP level. Keep the least actual word
    # count on objective ties. In limited mode the state already fixes both fees.
    m=len(a)
    best=np.full((k+1,cap+1),-1,dtype=np.int64)
    words=np.zeros((k+1,cap+1),dtype=np.int64)
    pick=np.zeros((m,k+1,cap+1),dtype=np.bool_)
    best[0,0]=0
    for i in range(m):
        size=a[i]
        cost=w[i] if limited else 0
        for s in range(k,size-1,-1):
            for t in range(cap,cost-1,-1):
                old=best[s-size,t-cost]
                if old<0:
                    continue
                new=old+v[i]
                amt=words[s-size,t-cost]+w[i]
                if new>best[s,t] or (new==best[s,t] and amt<words[s,t]):
                    best[s,t]=new
                    words[s,t]=amt
                    pick[i,s,t]=True
    value,ns,nt=0,0,0
    for s in range(k+1):
        for t in range(cap+1):
            if best[s,t]>value:
                value=best[s,t]
                ns,nt=s,t
    out=np.zeros(m,dtype=np.bool_)
    for i in range(m-1,-1,-1):
        if pick[i,ns,nt]:
            out[i]=True
            ns-=a[i]
            if limited:
                nt-=w[i]
    assert ns==nt==0
    return out,value


def shortlist(a,w,v,k,limit):
    """Safe equal-cost compression. Never retain zero utility, given positive size."""
    permitted=(a<=k)&(v>0)
    if limit is not None:
        permitted &= w<=limit
    keep=np.flatnonzero(permitted)
    if len(keep)<40:
        return keep
    # Exact same pair of fees: a feasible set uses at most K//size such rows.
    # Within equal scores retain lower indices. Restore natural order at the end.
    order=keep[np.lexsort((keep,-v[keep],w[keep],a[keep]))]
    heads=np.r_[True,(np.diff(a[order])!=0)|(np.diff(w[order])!=0)]
    ix=np.arange(len(order))
    rank=ix-np.maximum.accumulate(np.where(heads,ix,0))
    allowed=k//a[order]
    if limit is not None:
        allowed=np.minimum(allowed,np.where(w[order]==0,k,limit//np.maximum(1,w[order])))
    return np.sort(order[rank<allowed])


def pack(size,words,weight,budget,ceiling=10):
    a,w,v=[np.asarray(q) for q in (size,words,weight)]
    if (any(q.ndim!=1 or q.dtype.kind not in 'iu' for q in (a,w,v)) or
            not len(a)==len(w)==len(v) or np.any(a<1) or np.any(w<0) or np.any(v<0) or
            type(ceiling) is not int or ceiling<0 or
            (budget is not None and (type(budget) is not int or budget<0))):
        raise ValueError("Invalid paragraph size, cost, score or budget")
    if not len(a):
        return [],0
    if max(map(lambda x:int(x.max()),[a,w,v]))*max(1,ceiling)>2**60:
        raise OverflowError("Integer range exceeded")
    a,w,v=[q.astype(np.int64,copy=False) for q in (a,w,v)]
    subset=shortlist(a,w,v,ceiling,budget)
    if not len(subset):
        return [],0
    # An upper bound avoids large tables when the supplied limit is slack.
    maximum=int(np.sort(w[subset])[-ceiling:].sum()) if ceiling else 0
    limited=budget is not None and budget<maximum
    mask,value=_solve(a[subset],w[subset],v[subset],ceiling,budget if limited else 0,limited)
    chosen=subset[mask]
    assert int(v[chosen].sum())==value and int(a[chosen].sum())<=ceiling
    assert budget is None or int(w[chosen].sum())<=budget
    return chosen.tolist(),int(value)
