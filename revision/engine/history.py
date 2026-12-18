"""Review a fixed transcript by whole turns under arbitrary downward-closed erasures.

Markers are nonempty strings, None means no write. Histories are rectangular,
oldest turn first. The caller supplies an exact predicate on frozensets of
turn indices, or uses a cost budget with optional protected turns. The scan
never reads gold values except through the requested reply callback.
"""
from dataclasses import dataclass,field
from math import inf
from typing import Callable
from .window import _mark,_pair
from .linear import _name,_mapping


def permissions(costs,budget,protected=()):
    """A concrete erasure policy: total price <= budget and no protected turns."""
    if (not isinstance(costs,(list,tuple)) or any(type(c) is not int or c<0 for c in costs)
            or type(budget) is not int or budget<0):
        raise ValueError("expected nonnegative integer turn prices and deletion budget")
    w=tuple(costs)
    locked=frozenset(protected)
    if any(type(t) is not int or not 0<=t<len(w) for t in locked):
        raise ValueError("invalid protected turn")
    def allows(indices):
        if any(type(i) is not int or not 0<=i<len(w) for i in indices):
            raise ValueError("unpriced turn")
        return not locked.intersection(indices) and sum(w[i] for i in indices)<=budget
    return allows


def _validate(draft,score,allows):
    if (not isinstance(draft,(tuple,list)) or not isinstance(score,(tuple,list))
            or not draft or len(draft)!=len(score) or not callable(allows) or not allows(frozenset())):
        raise ValueError("expected a nonempty transcript and a downward-closed policy containing the empty set")
    fields=tuple(sorted(_name(j) for j in _mapping(draft[0])))
    if not fields:
        raise ValueError("at least one observed slot required")
    for d,c in zip(draft,score):
        if _mapping(d).keys()!=set(fields) or _mapping(c).keys()!=set(fields):
            raise ValueError("unaligned transcript")
        _pair([d[i] for i in fields],[c[i] for i in fields],0)
    return fields


@dataclass(frozen=True)
class HistoryReview:
    questions:tuple[tuple[int,tuple[str,...]],...]
    writes:tuple[tuple[str,tuple[tuple[int,str],...]],...]
    n:int
    _allows:Callable=field(repr=False,compare=False)

    def display(self,removed=()):
        dropped=frozenset(removed)
        if (any(type(i) is not int or not 0<=i<self.n for i in dropped)
             or not self._allows(dropped)):
            raise ValueError("requested erasure outside the original menu")
        return {j:next(((i,v) for i,v in pairs if i not in dropped),None) for j,pairs in self.writes}


def review(draft,score,q,allows,answer):
    """Ask at most once per turn, for all still-relevant low positions.

    'allows' must be downward closed. The predicate is a trusted part of the
    task contract, it is not feasible to enumerate every subset to check it.
    The original policy is retained to guard HistoryReview.display.
    """
    fields=_validate(draft,score,allows)
    if type(q) not in (int,float) or q!=q or not callable(answer):
        raise ValueError("bad threshold or responder")
    writes={j:[] for j in fields}
    visible={j:frozenset() for j in fields}
    transcript=[]
    for t in reversed(range(len(draft))):
        if not visible:
            break
        ask=tuple(j for j in visible if score[t][j]<=q)
        changes={}
        if ask:
            transcript.append((t,ask))
            changes=dict(_mapping(answer(t,ask)))
            if changes.keys()!=set(ask):
                raise ValueError("reply must address exactly the requested positions")
        for j in tuple(visible):
            x=_mark(changes.get(j,draft[t][j]))
            if x is not None:
                writes[j].append((t,x))
                visible[j]|={t}
                if not allows(visible[j]):
                    del visible[j]
    return HistoryReview(tuple(transcript),tuple((j,tuple(writes[j])) for j in fields),len(draft),allows)


def score_dialogue(truth,draft,score,allows):
    """Calibration-only maximum over positions whose later writes can all be erased."""
    fields=_validate(draft,score,allows)
    if _validate(truth,score,allows)!=fields:
        raise ValueError("truth schema differs")
    z=-inf
    for j in fields:
        recent=set()
        for t in reversed(range(len(truth))):
            if not allows(frozenset(recent)):
                break
            if draft[t][j]!=truth[t][j]:
                z=max(z,score[t][j])
            if truth[t][j] is not None:
                recent.add(t)
    return z
