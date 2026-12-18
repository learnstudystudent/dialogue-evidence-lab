"""Enumerative coding of budget-visible interval antichains on a known ordered union.

Only the Boolean complete-group predicate is preserved. No answer generation.
All item coordinates are zero-based. Endpoint pairs used here are half-open.
"""
from __future__ import annotations

from bisect import bisect_right
from itertools import accumulate


class NonInterval(ValueError):
    """At least one observable minimal group has a gap."""


def _nat(x):
    return type(x) is int and x>=0


def _bits(v,width):
    if not _nat(v) or v.bit_length()>width:
        raise ValueError("bad bit field")
    return format(v,f"0{width}b") if width else ""


def _gamma(m):
    return "0"*(m.bit_length()-1)+format(m,"b")


def minimal(groups):
    seen = set(frozenset(g) for g in groups)
    return tuple(sorted((g for g in seen if not any(h<g for h in seen)),
                        key=lambda g:tuple(sorted(g))))


def explicit(groups,n):
    """Positive Elias gamma of m+1, then m n-bit masks, m may be zero."""
    return _gamma(len(groups)+1)+"".join(_bits(sum(1<<i for i in g),n) for g in groups)


def _read_explicit(code,n):
    p = code.find("1")
    if p<0 or 2*p+1>len(code):
        raise ValueError("truncated gamma field")
    off = 2*p+1
    m = int(code[p:off],2)-1
    if len(code)-off!=m*n:
        raise ValueError("truncated or trailing masks")
    return tuple(frozenset(j for j in range(n) if int(code[i:i+n],2)>>j & 1)
                 for i in range(off,len(code),n))


class Code:
    def __init__(self,costs,k=None,budget=None,positions=None):
        self.costs = tuple(costs)
        self.n = n = len(self.costs)
        if n<1 or not all(map(_nat,self.costs)):
            raise ValueError("nonempty universe and nonnegative integer costs required")
        self.k = n if k is None else k
        self.budget = sum(self.costs) if budget is None else budget
        if not _nat(self.k) or not _nat(self.budget):
            raise ValueError("invalid count or spending cap")
        self.u = frozenset(range(n))
        positions = tuple(range(n)) if positions is None else tuple(positions)
        if len(positions)!=n or not all(map(_nat,positions)) or any(
                b<=a for a,b in zip(positions,positions[1:])):
            raise ValueError("positions must be strictly increasing nonnegative integers")
        self.positions = positions
        prefix = list(accumulate(self.costs,initial=0))
        cap = [0]*n
        boundary = n
        for i in range(n-1,-1,-1):
            if i+1<n and positions[i+1]!=positions[i]+1:
                boundary = i+1
            limit = bisect_right(prefix,prefix[i]+self.budget,lo=i)-1
            cap[i] = min(boundary,i+self.k,limit)
        assert all(i<=v and (i==0 or cap[i-1]<=v) for i,v in enumerate(cap))
        self.cap = tuple(cap)
        # suffix[i][d-i] counts completions whose next roof entry is >=d.
        self.suffix = suffix = [None]*n
        for i in range(n-1,-1,-1):
            row = [0]*(cap[i]-i+2)
            for d in range(cap[i],i-1,-1):
                branch = 1 if i==n-1 else suffix[i+1][max(0,d-i-1)]
                row[d-i] = row[d-i+1]+branch
            suffix[i] = tuple(row)
        self.exclude = int(self.legal(self.u))
        self.count = suffix[0][0]-self.exclude
        self.width = (self.count-1).bit_length()
        assert self.count>=1

    def legal(self,x):
        x = frozenset(x)
        if not all(_nat(i) and i<self.n for i in x):
            raise ValueError("position outside known universe")
        return len(x)<=self.k and sum(self.costs[i] for i in x)<=self.budget

    def visible(self,groups):
        f = tuple(frozenset(g) for g in groups)
        if not f or any(not g or not all(_nat(x) for x in g) for g in f):
            raise ValueError("nonempty groups and family required")
        if frozenset.union(*f)!=self.u:
            raise ValueError("family must cover public union")
        return minimal(g for g in f if self.legal(g))

    def _rank(self,visible):
        jumps = {}
        for g in visible:
            l,r = min(g),max(g)+1
            if len(g)!=r-l or r>self.cap[l]:
                raise NonInterval("observable witness crosses an unselected position or a physical gap")
            jumps[l] = r
        p = rank = 0
        for i,arr in enumerate(self.suffix):
            lo = max(i,p)
            p = jumps.get(i,lo)
            assert lo<=p<=self.cap[i]
            rank += arr[lo-i]-arr[p-i]
        assert self.exclude<=rank<self.count+self.exclude
        return rank-self.exclude

    def encode(self,groups):
        return self._rank(self.visible(groups))

    def decode(self,rank):
        if not _nat(rank) or rank>=self.count:
            raise ValueError("unused or invalid code")
        rank += self.exclude
        p = 0
        result = []
        for i,arr in enumerate(self.suffix):
            lo = max(i,p)
            a,b = lo,self.cap[i]+1
            while b-a>1:
                m = (a+b)//2
                if arr[lo-i]-arr[m-i]<=rank:
                    a = m
                else:
                    b = m
            rank -= arr[lo-i]-arr[a-i]
            if a>lo:
                result.append(frozenset(range(i,a)))
            p = a
        assert rank==0
        return tuple(result)

    def witness(self,rank):
        return self.decode(rank)+(self.u,)

    def hit(self,rank,x):
        x = frozenset(x)
        if not self.legal(x):
            raise ValueError("query outside the guaranteed domain")
        return any(g<=x for g in self.decode(rank))

    def pack(self,groups):
        """One mode bit, then rank or a complete list. Exact even off the interval model."""
        v = self.visible(groups)
        try:
            return "0"+_bits(self._rank(v),self.width)
        except NonInterval:
            return "1"+explicit(v,self.n)

    def unpack(self,bits):
        if not bits or not isinstance(bits,str) or set(bits)-set("01"):
            raise ValueError("not a bit string")
        if bits[0]=="0":
            if len(bits)!=self.width+1:
                raise ValueError("incorrect rank width")
            return self.decode(int(bits[1:] or "0",2))
        v = _read_explicit(bits[1:],self.n)
        if self.pack(v+(self.u,))!=bits:
            raise ValueError("noncanonical fallback")
        return v
