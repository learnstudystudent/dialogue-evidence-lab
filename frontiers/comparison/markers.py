"""Audit a binary relevance export with one extra bit per relevant item.

Input: nonempty universe U of relevant items. A family may have redundant
supersets. Its union must be U. 'required' marks items present in every row,
'sufficient' marks items standing alone as a complete row. It is assumed that
the exporter computes these bits from genuine group annotations. No text or
labels from other queries can recover them automatically.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Marker:
    universe: frozenset
    marked: frozenset
    kind: str = "required"

    def __post_init__(self):
        u=frozenset(self.universe)
        m=frozenset(self.marked)
        if self.kind not in ("required","sufficient") or not u or not m<=u:
            raise ValueError("invalid marker information")
        if len(u)==1 and m!=u:
            raise ValueError("a single item must be both required and sufficient")
        object.__setattr__(self,"universe",u)
        object.__setattr__(self,"marked",m)

    @classmethod
    def encode(cls, family, kind="required"):
        f=tuple(frozenset(g) for g in family)
        if not f or not all(f):
            raise ValueError("nonempty groups required")
        u=frozenset.union(*f)
        bits=(frozenset.intersection(*f) if kind=="required" else
              frozenset(i for g in f if len(g)==1 for i in g))
        return cls(u,bits,kind)

    def single(self, items):
        """Minimum and maximum possible whole-group hit for this retrieval."""
        x=self.universe.intersection(items)
        m=self.marked
        if self.kind=="required":
            hi=bool(x) and m<=x
            lo=m<=x and len(self.universe)-len(x)<=1
        else:
            hi=bool(x&m) or len(x)>=2
            lo=bool(x&m) or x==self.universe
        return int(lo),int(hi)

    def paired(self, left, right):
        """Sharp A minus B interval with a common unknown family."""
        x=self.universe.intersection(left)
        y=self.universe.intersection(right)
        lx,hx=self.single(x)
        ly,hy=self.single(y)
        # A strict win needs an element outside the other prefix. On these
        # marker classes this condition plus individual feasibility suffices.
        def upper(a,b,ha,lb):
            if ha and not lb and a-b:
                return 1
            return -1 if not ha and lb else 0
        return -upper(y,x,hy,lx),upper(x,y,hx,ly)

    def winning_family(self, winner, loser):
        """Return a compatible family witnessing a strict win, or None."""
        u,m=self.universe,self.marked
        x,y=u.intersection(winner),u.intersection(loser)
        if self.paired(x,y)[1]!=1:
            return None
        if self.kind=="required":
            f=frozenset((u,x,*(u-{j} for j in u-m)))
        else:
            f=frozenset((u,*(frozenset((i,)) for i in m)))
            if not x&m:
                f=f|{x}
        if (Marker.encode(f,self.kind)!=self or not any(g<=x for g in f)
                or any(g<=y for g in f)):
            raise ArithmeticError("invalid separating family")
        return f
