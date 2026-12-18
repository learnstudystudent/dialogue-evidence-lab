"""Sharp endpoint-only certificates for a single unknown interval of length <=3.

Array layout is end-indexed: w[r,j] is mass of [r-j,r], j=0,1,2.
All public numeric scores are non-negative integers, with no floating point
comparisons. To apply to different documents, concatenate their rows and
pass breaks[i]=True at the end of each component, or use from_joint().
"""
from __future__ import annotations
from pathlib import Path
import sys
from dataclasses import dataclass
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"decision"))
from packing import validated, _pack, objective


def _int(v):
    x = np.asarray(v)
    if x.ndim!=1 or not len(x) or x.dtype.kind not in "iu" or np.any(x<0):
        raise ValueError("expected a non-empty nonnegative integer vector")
    if sum(map(int,x))>2**56:
        raise OverflowError("mass exceeds exact arithmetic range")
    return np.ascontiguousarray(x,dtype=np.int64)


def _mask(v,n):
    x = np.asarray(v)
    if x.shape!=(n,) or x.dtype.kind not in "iub" or np.any((x!=0)&(x!=1)):
        raise ValueError("expected Boolean mask")
    return x.astype(bool)


def _left(x):
    y = np.empty_like(x)
    y[0] = 0
    y[1:] = x[:-1]
    return y


def _right(x):
    y = np.empty_like(x)
    y[-1] = 0
    y[:-1] = x[1:]
    return y


def margins(w):
    return (w[:,0]+_right(w[:,1])+_right(_right(w[:,2])),w.sum(axis=1))


def isolated(x):
    return x & ~_left(x) & ~_right(x)


def _add_moves(w,z):
    """May contain negative pair coefficients only in the auxiliary DP."""
    out = w.copy()
    out[:,0] += z
    out[1:,1] -= z[1:]+z[:-1]
    out[2:,2] += z[1:-1]
    return out


@dataclass(frozen=True)
class Certificate:
    regret: int
    rival: np.ndarray
    witness: np.ndarray


class Endpoints:
    def __init__(self,start,end,breaks=None):
        s,e = _int(start),_int(end)
        if len(s)!=len(e) or int(s.sum())!=int(e.sum()):
            raise ValueError("unbalanced endpoint masses")
        self.n = len(s)
        self.total = int(s.sum())
        self.s,self.e = s.copy(),e.copy()
        flux = np.cumsum(s-e)
        if breaks is not None and np.any(flux[_mask(breaks,len(s))]!=0):
            raise ValueError("positive flow across a document boundary or missing item")
        triple = np.maximum(0,flux-s)
        pair = flux-triple-_right(triple)
        if np.any(pair<0) or triple[0] or triple[-1]:
            raise ValueError("no coupling of lengths one to three")
        self.base = np.column_stack((s-flux+triple,_left(pair),_left(triple)))
        self.delta = np.minimum(pair,_left(pair))
        self.item = s+_left(flux)
        self.check(self.base)

    @classmethod
    def from_joint(cls,weights,breaks=None):
        w = np.asarray(weights)
        if w.ndim!=2 or w.shape[1]!=3 or len(w)<1:
            raise ValueError("expected a nonempty n by 3 end-indexed table")
        w = _int(w.ravel()).reshape(w.shape)
        if w[0,1] or w[0,2] or (len(w)>1 and w[1,2]):
            raise ValueError("interval extends before start")
        form = cls(*margins(w),breaks=breaks)
        form.check(w)
        z = _right(w[:,2]-form.base[:,2])
        assert np.all(z>=0) and np.array_equal(w,_add_moves(form.base,z))
        return form

    def check(self,w):
        if w.shape!=(self.n,3) or np.any(w<0) or w[0,1] or np.any(w[:2,2]):
            raise ValueError("invalid interval table")
        s,e = margins(w)
        if np.any(self.s!=s) or np.any(self.e!=e):
            raise ValueError("witness has incorrect marginals")

    def bounds(self,x,y=None):
        """Sharp range of score(x)-score(y), y defaults to the empty selection."""
        x = _mask(x,self.n)
        y = np.zeros_like(x) if y is None else _mask(y,self.n)
        ix,iy = isolated(x),isolated(y)
        gap = objective(self.base,x)-objective(self.base,y)
        return gap-int(self.delta[iy & ~ix].sum()),gap+int(self.delta[ix & ~iy].sum())

    def witness(self,x,y=None):
        """Return a maximizing coupling for x minus y. Swap x,y for the minimum."""
        x = _mask(x,self.n)
        y = np.zeros_like(x) if y is None else _mask(y,self.n)
        z = self.delta*(isolated(x) & ~isolated(y))
        w = _add_moves(self.base,z)
        self.check(w)
        assert objective(w,x)-objective(w,y)==self.bounds(x,y)[1]
        return w

    def maximin(self,cost,k=10,cap=None):
        """Optimum worst absolute model score. No claim of minimum regret."""
        w,c,k,b = validated(self.base,cost,k,cap)
        x,v = _pack(w,c,k,b)
        assert self.bounds(x)[0]==v
        return x,int(v)

    def regret(self,x,cost,k=10,cap=None):
        """Worst achievable gap to the best feasible rival under *the same* coupling."""
        x = _mask(x,self.n)
        w,c,k,b = validated(self.base,cost,k,cap)
        if x.sum()>k or c[x].sum()>b:
            raise ValueError("selection violates this budget")
        bonus = self.delta*(~isolated(x))
        # A signed internal table, not a distribution. Every prefix score is
        # base coverage plus nonnegative bonuses, so -1 is still a safe sentinel.
        aux = _add_moves(w,bonus)
        y,v = _pack(aux,c,k,b)
        gap = int(v)-objective(w,x)
        assert gap>=0 and y.sum()<=k and c[y].sum()<=b
        witness = self.witness(y,x)
        assert objective(witness,y)-objective(witness,x)==gap
        return Certificate(gap,y,witness)
