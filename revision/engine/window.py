"""Audit last-write views, with cancellation of any k distinct entries.

All sequences run oldest to newest. A marker is either a nonempty string or
None (no write). Observations include the original position as well as the
label. Distinct writes with the same label are therefore distinguishable.
"""
from dataclasses import dataclass
from math import inf,isfinite
from typing import Callable


def _limit(k):
    if k is not None and (type(k) is not int or k<0):
        raise ValueError("expected a nonnegative deletion limit or None")


def _mark(x):
    if x is not None and (type(x) is not str or not x.strip()):
        raise ValueError("expected a nonempty marker or None")
    return x


def _checked(data):
    if not isinstance(data,(list,tuple)):
        raise ValueError("expected a marker sequence")
    return tuple(map(_mark,data))


def _pair(data,score,k):
    _limit(k)
    x=_checked(data)
    if (not isinstance(score,(list,tuple)) or len(score)!=len(x)
           or not all(type(v) in (int,float) and isfinite(v) for v in score)):
        raise ValueError("one finite confidence per position required")
    return x


def window(history,k):
    """Indices with at most k later nonempty writes, in reverse time order."""
    _limit(k)
    h=_checked(history)
    left=k
    for i in range(len(h)-1,-1,-1):
        yield i
        if h[i] is not None and left is not None:
            if left==0:
                break
            left-=1


def signature(history,k):
    """Exact equivalence class under every deletion set of size at most k."""
    return tuple((i,history[i]) for i in window(history,k) if history[i] is not None)


def critical_score(truth,draft,score,k):
    """Calibration only. An empty maximum is -infinity."""
    x=_pair(draft,score,k)
    y=_checked(truth)
    if len(x)!=len(y):
        raise ValueError("truth and draft are misaligned")
    return max((score[i] for i in window(y,k) if y[i]!=x[i]), default=-inf)


@dataclass(frozen=True)
class Result:
    asked: tuple[int,...]
    final: tuple[str|None,...]
    view: tuple[tuple[int,str],...]


def scan(draft,score,q,k,answer: Callable[[int],str|None]):
    """Ask a callback for low-confidence entries until the view is certified.

    The callback is given the entry index only. Unvisited history is preserved
    for provenance but remains uncertified. A cancellation budget change
    requires a new scan, with any existing answers carried over by the caller.
    """
    data=list(_pair(draft,score,k))
    if type(q) not in (int,float) or q!=q or not callable(answer):
        raise ValueError("invalid threshold or answer function")
    asked=[]
    kept=[]
    for i in range(len(data)-1,-1,-1):
        if score[i]<=q:
            data[i]=_mark(answer(i))
            asked.append(i)
        if data[i] is not None:
            kept.append((i,data[i]))
            if k is not None and len(kept)>k:
                break
    return Result(tuple(asked),tuple(data),tuple(kept))
