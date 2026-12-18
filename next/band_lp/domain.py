"""Input validation and feasible marginal rounding with exact integers."""
from dataclasses import dataclass
from itertools import accumulate
from fractions import Fraction as F


@dataclass(frozen=True)
class Domain:
    a: tuple
    b: tuple
    c: tuple
    k: int
    B: int
    h: int
    ends: frozenset

    @staticmethod
    def parse(data):
        a,b,c = [tuple(data[z]) for z in ("start_mass","end_mass","costs")]
        n = len(a)
        k,B,h = data["max_items"],data.get("max_cost"),data.get("width",3)
        if B is None:
            B = sum(c)
        cuts = tuple(data.get("break_after",[]))
        if (n==0 or len(b)!=n or len(c)!=n or any(type(i) is not int or i<0
            for i in a+b+c+(k,B,h)+cuts) or h<1 or not sum(a) or sum(a)!=sum(b)
            or any(i<1 or i>n for i in cuts) or len(cuts)!=len(set(cuts))):
            raise ValueError("invalid integer margins, costs, width or breaks")
        k = min(k,n)
        h = min(h,n)
        ends = frozenset(cuts+(n,))
        A,D = [0]+list(accumulate(a)),[0]+list(accumulate(b))
        for i in range(1,n+1):
            if not A[max(0,i-h+1)]<=D[i]<=A[i] or (i in ends and A[i]!=D[i]):
                raise ValueError("infeasible ordered endpoints")
        if B>=sum(sorted(c,reverse=True)[:k]):
            c,B = (0,)*n,0
        return Domain(a,b,c,k,B,h,ends)

    @property
    def total(self):
        return sum(self.a)


def error_coefficient(s):
    """Sharp uniform L1 coefficient for ordered block marginal perturbations.

    K and h have already been clipped to n. Full bands are essential.
    The coefficient is a worst case over all compatible input pairs of a
    given width and cardinality, not an assertion about each specific pair.
    """
    if s.k==0:
        return F(0)
    if s.h==1:
        return F(1,2)
    return F(s.k+int(s.h>2),2)


def error_bound(s,displacement):
    return min(F(1),error_coefficient(s)*displacement)


def quantize(data,M):
    """Exact integer CDF flooring, normalized to total M. No binary rounding."""
    s = Domain.parse(data)
    if not isinstance(M,int) or isinstance(M,bool) or M<1:
        raise ValueError("resolution must be a positive integer")
    out = dict(data)
    distortion = F(0)
    for key,v in (("start_mass",s.a),("end_mass",s.b)):
        t = [0]+[x*M//s.total for x in accumulate(v)]
        y = [b-a for a,b in zip(t,t[1:])]
        out[key] = y
        distortion += sum(abs(F(q,M)-F(p,s.total)) for p,q in zip(v,y))
    Domain.parse(out)
    eta = error_bound(s,distortion)
    assert eta<=min(1,F(2*s.k*len(s.a),M))
    return out,eta
