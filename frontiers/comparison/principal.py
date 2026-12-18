"""One fixed bit per item. Store the unique minimal group or the zero mask.

On a zero mask a second minimal group must exist. The same unknown family
constrains the two prefixes. For n=2 only one hit predicate has a zero mask.
"""
from dataclasses import dataclass


def minima(rows):
    f=frozenset(frozenset(g) for g in rows)
    if not f or not all(f):
        raise ValueError("nonempty family of nonempty groups required")
    return tuple(g for g in f if not any(h<g for h in f))


@dataclass(frozen=True)
class Principal:
    universe: frozenset
    group: frozenset

    def __post_init__(self):
        u,g=map(frozenset,(self.universe,self.group))
        if not u or not g<=u or (len(u)==1 and not g):
            raise ValueError("invalid principal code")
        object.__setattr__(self,"universe",u)
        object.__setattr__(self,"group",g)

    @classmethod
    def encode(cls, rows):
        f=tuple(frozenset(g) for g in rows)
        ms=minima(f)
        return cls(frozenset.union(*f),ms[0] if len(ms)==1 else frozenset())

    def single(self,items):
        x=self.universe.intersection(items)
        if self.group:
            h=int(self.group<=x)
            return h,h
        if len(self.universe)==2:
            return int(bool(x)),int(bool(x))
        return int(x==self.universe),int(bool(x))

    def paired(self,left,right):
        u=self.universe
        x,y=u.intersection(left),u.intersection(right)
        if self.group or len(u)==2:
            d=self.single(x)[0]-self.single(y)[0]
            return d,d
        def upper(a,b):
            if a-b and (len(u-b)>=2 or len(a)>=2):
                return 1
            return -int(not a and b==u)
        return -upper(y,x),upper(x,y)

    def winning_family(self,winner,loser):
        u=self.universe
        x,y=u.intersection(winner),u.intersection(loser)
        if self.paired(x,y)[1]!=1:
            return None
        if self.group:
            rows=(self.group,u)
        else:
            i=next(iter(x-y))
            other=u-y-{i}
            if other:
                j=next(iter(other))
                rows=(frozenset([i]),frozenset([j]),u)
            else:
                a=next(iter(x-{i}))
                b=next(iter(u-{i,a}))
                rows=(frozenset([i,a]),frozenset([i,b]),u)
        if (Principal.encode(rows)!=self or not any(g<=x for g in rows)
                or any(g<=y for g in rows)):
            raise ArithmeticError("bad principal witness")
        return frozenset(rows)
