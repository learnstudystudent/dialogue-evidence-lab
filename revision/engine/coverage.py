"""Calibration for a fixed sequence of offline dialogue turns.

The event is at least one wrongly accepted proposal in a new *dialogue*.
No assumptions about independence of the turns in a dialogue are needed.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import ceil, fsum, isfinite, inf


def cutoff(maxima,alpha):
    """Strict > is part of the contract. Empty per-session maxima are -inf."""
    a=Fraction(str(alpha))
    if not 0<a<1:
        raise ValueError("alpha outside (0,1)")
    scores=list(maxima)
    if not scores or any(not isfinite(x) and x!=-inf for x in scores):
        raise ValueError("nonempty finite scores or -inf required")
    k=ceil((len(scores)+1)*(1-a))
    return sorted(scores)[k-1] if k<=len(scores) else inf


@dataclass(frozen=True)
class SetAudit:
    """An additive scoring rule over all subsets of a declared vocabulary."""
    names: tuple[str,...]
    choice: frozenset[str]
    margins: tuple[float,...]
    quality: float

    def __post_init__(self):
        if (not self.names or len(set(self.names))!=len(self.names)
            or len(self.margins)!=len(self.names)
            or any(type(x) is not str or not x for x in self.names)
            or not self.choice<=set(self.names)
            or any(not isfinite(x) or x<0 for x in self.margins)
            or not isfinite(self.quality)):
            raise ValueError("bad audit schema")

    def score(self,slots):
        if isinstance(slots,(str,bytes)) or not isinstance(slots,(list,tuple,set,frozenset)):
            return -inf
        if not all(type(s) is str for s in slots):
            return -inf
        keys=frozenset(slots)
        if not keys<=set(self.names):
            return -inf
        mismatch=keys^self.choice
        return self.quality-fsum(m for k,m in zip(self.names,self.margins) if k in mismatch)

    def worst_wrong(self,truth):
        """Upper envelope over every incorrect set, attained by a closest one."""
        if frozenset(truth)!=self.choice:
            return self.quality
        return self.quality-min(self.margins)

    def accepted(self,slots,q):
        return self.score(slots)>q

    def editable(self,q):
        """Labels that can be flipped individually while staying above q."""
        return tuple(k for k,m in zip(self.names,self.margins) if self.quality-m>q)
