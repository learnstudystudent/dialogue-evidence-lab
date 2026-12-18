"""Exact short-group packing with a count ceiling and an optional second cost.

Rows sorted in physical document order. w[i,j] scores selecting all j+1
consecutive positions ending at i. Invalid spans (across a gap or boundary)
must have weight zero. All weights and costs are nonnegative int64 values.
"""
import numpy as np
from numba import njit


@njit
def _pack(w,cost,k,b):
    n = len(cost)
    # tail counts consecutive selected rows in candidate order, truncated at 2.
    # Nonexistent intervals already carry weight zero, including at boundaries.
    parent = np.empty((n,k+1,3,b+1),dtype=np.int8)
    old = np.full((k+1,3,b+1),-1,dtype=np.int64)
    new = np.empty_like(old)
    old[0,0,0] = 0
    for i in range(n):
        c = cost[i]
        u = w[i,0]
        v = u+w[i,1]
        z = v+w[i,2]
        new.fill(-1)
        for j in range(min(k,i)+1):
            for t in range(b+1):
                a = old[j,0,t]
                x = old[j,1,t]
                y = old[j,2,t]
                best,mode = a,0
                if x>best:
                    best,mode = x,1
                if y>best:
                    best,mode = y,2
                new[j,0,t] = best
                parent[i,j,0,t] = mode
                if j==k or t+c>b or best<0:
                    continue
                if a>=0:
                    new[j+1,1,t+c] = a+u
                    parent[i,j+1,1,t+c] = 0
                if y>=0 and (x<0 or y+z>x+v):
                    new[j+1,2,t+c] = y+z
                    parent[i,j+1,2,t+c] = 2
                elif x>=0:
                    new[j+1,2,t+c] = x+v
                    parent[i,j+1,2,t+c] = 1
        old,new = new,old
    high = -1
    count = tail = budget = 0
    for j in range(k+1):
        for t in range(b+1):
            for mode in range(3):
                if old[j,mode,t]>high:
                    high = old[j,mode,t]
                    count,tail,budget = j,mode,t
    mask = np.zeros(n,dtype=np.bool_)
    for i in range(n-1,-1,-1):
        mode = parent[i,count,tail,budget]
        if tail>0:
            mask[i] = True
            count -= 1
            budget -= cost[i]
        tail = mode
    assert count==0 and budget==0
    return mask,high


@njit
def _individual(score,cost,k,b):
    n = len(cost)
    take = np.zeros((n,k+1,b+1),dtype=np.bool_)
    dp = np.full((k+1,b+1),-1,dtype=np.int64)
    dp[0,0] = 0
    for i in range(n):
        c = cost[i]
        for j in range(min(k,i+1),0,-1):
            for t in range(c,b+1):
                old = dp[j-1,t-c]
                if old>=0 and old+score[i]>dp[j,t]:
                    dp[j,t] = old+score[i]
                    take[i,j,t] = True
    high = -1
    count = budget = 0
    for j in range(k+1):
        for t in range(b+1):
            if dp[j,t]>high:
                high = dp[j,t]
                count,budget = j,t
    mask = np.zeros(n,dtype=np.bool_)
    for i in range(n-1,-1,-1):
        if take[i,count,budget]:
            mask[i] = True
            count -= 1
            budget -= cost[i]
    assert count==0 and budget==0
    return mask,high


@njit
def _greedy(w,cost,k,b):
    n = len(cost)
    chosen = np.zeros(n,dtype=np.bool_)
    while k>0:
        win,den,idx,length,spend = 0,1,-1,0,0
        for i in range(n):
            need = words = 0
            for j in range(min(i+1,3)):
                if not chosen[i-j]:
                    need += 1
                    words += cost[i-j]
                if need>0 and need<=k and words<=b and w[i,j]*den>win*need:
                    win,den,idx,length,spend = w[i,j],need,i,j+1,words
        if idx<0:
            break
        chosen[idx-length+1:idx+1] = True
        k -= den
        b -= spend
    return chosen


def marginals(w):
    out = w.sum(axis=1)
    out[:-1] += w[1:,1]+w[1:,2]
    out[:-2] += w[2:,2]
    return out


def objective(w,mask):
    mask = np.asarray(mask,dtype=bool)
    return int(w[mask,0].sum()+w[1:,1][mask[1:]&mask[:-1]].sum()+
               w[2:,2][mask[2:]&mask[1:-1]&mask[:-2]].sum())


def validated(w,cost,k,cap):
    w,cost = np.asarray(w),np.asarray(cost)
    n = len(cost)
    if (w.shape!=(n,3) or cost.shape!=(n,) or w.dtype.kind not in "iu" or
        cost.dtype.kind not in "iu" or np.any(w<0) or np.any(cost<0) or
        (n and np.any(w[0,1:])) or (n>1 and w[1,2]) or
        type(k) is not int or k<0 or (cap is not None and (type(cap) is not int or cap<0))):
        raise ValueError("invalid lengths, non-integer weights, boundary or budget")
    wi = np.ascontiguousarray(w,dtype=np.int64)
    ci = np.ascontiguousarray(cost,dtype=np.int64)
    if sum(map(int,w.flat))>2**60 or sum(map(int,cost))>2**60:
        raise OverflowError("outside supported int64 range")
    k = min(n,k)
    if cap is None or cap>=int(np.sort(ci)[n-k:].sum()):
        return wi,np.zeros_like(ci),k,0
    return wi,ci,k,cap


def solve(w,cost,k=10,cap=None):
    """Return chosen row indices and the optimal additive group score."""
    w,c,k,b = validated(w,cost,k,cap)
    mask,value = _pack(w,c,k,b)
    assert value==objective(w,mask) and mask.sum()<=k
    assert cap is None or np.asarray(cost)[mask].sum()<=cap
    return np.flatnonzero(mask).tolist(),int(value)


def compare(w,single,cost,k=10,cap=None):
    w,c,k,b = validated(w,cost,k,cap)
    s = np.ascontiguousarray(single,dtype=np.int64)
    if len(s)!=len(w) or np.any(s<0) or sum(map(int,s))>2**60:
        raise ValueError("bad item scores")
    d,v = _pack(w,c,k,b)
    i,vi = _individual(s,c,k,b)
    m,vm = _individual(marginals(w),c,k,b)
    g = _greedy(w,c,k,b)
    out = dict(D=d,I=i,M=m,G=g)
    assert objective(w,d)==v and int(s[i].sum())==vi and int(marginals(w)[m].sum())==vm
    for mask in out.values():
        assert mask.sum()<=k and (cap is None or np.asarray(cost)[mask].sum()<=cap)
        assert objective(w,mask)<=v
    return out
