"""Exact shared-group bounds for paired completion-time scores.

a[i] and b[i] are positive ranks, with missing items assigned a common final
rank whose utility is zero. Utilities can be exact Fractions and must be
nonincreasing. Duplicate ranks are allowed. Index vocabulary is 0..n-1.
"""
from fractions import Fraction
from functools import lru_cache


@lru_cache(maxsize=200)
def reciprocal(r):
    return Fraction(1,r) if 1 <= r <= 100 else Fraction()


def validate(a,b,s,utility):
    if not (len(a)==len(b) and type(s) is int and 1<=s<=len(a)):
        raise ValueError("equal nonempty arrays and a feasible integer group size required")
    levels=sorted(set(a)|set(b))
    if any(type(v) is not int or v<=0 for v in levels):
        raise ValueError("use positive integer ranks, including a final missing rank")
    if any(utility(v)<utility(w) for v,w in zip(levels,levels[1:])):
        raise ValueError("utility must be nonincreasing")


def finish(g,r):
    return min(max(r[i] for i in row) for row in g)


def advantage(g,a,b,utility=reciprocal):
    return utility(finish(g,a))-utility(finish(g,b))


def upper(a,b,s=1,utility=reciprocal):
    """Return sharp maximum A-B and one common family attaining it.

    Supply s=1 for binary qrels alone. s can mean a known minimum or just
    a lower bound on every group's size. Redundant supersets are legal here.
    """
    validate(a,b,s,utility)
    ordered=sorted(range(len(a)),key=a.__getitem__)
    cutoff=a[ordered[s-1]]
    gain,i=max((utility(max(cutoff,v))-utility(b[j]),j) for j,v in enumerate(a))
    top=frozenset(ordered[:s])
    g=top if i in top else frozenset((*ordered[:s-1],i))
    fam=(g,) if s==len(a) else (g,frozenset(ordered))
    if advantage(fam,a,b,utility)!=gain:
        raise ArithmeticError("inconsistent attaining family")
    return gain,fam


def upper_degrees(a,b,margins,utility=reciprocal):
    """Maximum with all row sizes and item degrees fixed.

    Requires evidence_bounds.Margins.witness(allowed_set, forbidden_prefix).
    The frontier walk takes at most |distinct a|+|distinct b| oracle calls.
    """
    validate(a,b,margins.sizes[0],utility)
    if len(margins.degrees)!=len(a):
        raise ValueError("incompatible universe")
    steps=sorted(set(b))
    cursor=0
    best=None
    for ra in sorted(set(a)):
        allowed=frozenset(i for i,v in enumerate(a) if v<=ra)
        while cursor < len(steps):
            rb=steps[cursor]
            avoid=frozenset(i for i,v in enumerate(b) if v<rb)
            g=margins.witness(allowed,avoid)
            if g is None:
                break
            value=utility(ra)-utility(rb)
            if best is None or value>best[0]:
                best=(value,g)
            cursor+=1
        if cursor==len(steps):
            break
    if best is None:
        raise ValueError("infeasible margins")
    if advantage(best[1],a,b,utility)!=best[0]:
        raise ArithmeticError("attained value does not certify the optimum")
    return best


def interval(a,b,s=1,utility=reciprocal,margins=None):
    if margins is not None:
        return (-upper_degrees(b,a,margins,utility)[0],
                 upper_degrees(a,b,margins,utility)[0])
    return -upper(b,a,s,utility)[0],upper(a,b,s,utility)[0]


def relaxed(a,b,binary):
    """Invalid as a sharp claim in general. Different families at each cutoff."""
    times=sorted({v for v in (*a,*b) if v<=100})+[101]
    lo=hi=Fraction()
    for t,nxt in zip(times,times[1:]):
        weight=reciprocal(t)-reciprocal(nxt)
        x,y=(frozenset(i for i,v in enumerate(r) if v<=t) for r in (a,b))
        l,u=binary(x,y)
        lo+=weight*l
        hi+=weight*u
    return lo,hi
