"""Recover visible total-effect columns from target-only exact responses.

No code in this module reads a graph, its edges, hidden responses or an
unknown topological order. Integer field identifiers are 0,...,n-1.
"""
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Mapping

Oracle = Callable[[dict[int, int]], Mapping[int, int | Fraction]]


@dataclass
class Recovery:
    columns: dict[int, tuple[Fraction, ...]]
    paths: dict[int, tuple[int, ...]]
    calls: int
    peak_width: int


def _validate(n, targets, k):
    ts = tuple(targets)
    if (type(n) is not int or type(k) is not int or n < 1 or k < 1 or not ts
            or not all(type(t) is int and 0 <= t < n for t in ts)
            or len(set(ts)) != len(ts)):
        raise ValueError("expected positive n,k and distinct target IDs in range(n)")
    return tuple(sorted(ts))


def known_order_optimum(n: int, targets, k: int) -> int:
    """Exact worst-case query count for arbitrary real DAG weights, known order."""
    ts = _validate(n, targets, k)
    # Zero-based IDs. Last target m has m possible predecessors.
    m = max(ts)
    return m + (sum(j for j in range(m) if j not in ts) if k >= 2 else 0)


def recover(n: int, targets, k: int, oracle: Oracle, *, known_order=False) -> Recovery:
    """Query the oracle with one +1 shift and selected explicit zeros, no history.

    Every query runs afresh. An explicit zero detaches the incoming edges.
    The oracle returns precisely the requested target *shifts*, in a mapping.
    If known_order=True, every edge must point from a lower ID to a higher ID.
    This precondition cannot in general be checked from the queried values.
    """
    ts = _validate(n, targets, k)
    if type(known_order) is not bool:
        raise ValueError("known_order must be boolean")
    cache: dict[tuple[int, tuple[int, ...]], dict[int, Fraction]] = {}
    peak = 0

    def coefficient(i, blockers, t):
        nonlocal peak
        key = (i, tuple(sorted(blockers)))
        if key not in cache:
            if i in blockers or len(blockers) + 1 > k:
                raise ArithmeticError("invalid probe")
            cmd = dict.fromkeys(blockers, 0)
            cmd[i] = 1
            peak = max(peak, len(cmd))
            ans = oracle(cmd)
            if set(ans) != set(ts) or not all(type(ans[z]) in (int, Fraction) for z in ts):
                raise ValueError("oracle must return exact integer or rational shifts for T")
            cache[key] = {z: Fraction(ans[z]) for z in ts}
        return cache[key][t]

    # The path of a discovered vertex is the vertex itself followed by
    # the path of its discoverer. This suffix sharing is essential for cost.
    paths = {t: (t,) for t in ts}
    queue = deque(ts)
    columns = {}
    while queue:
        j = queue.popleft()
        path = paths[j]
        t = path[-1]
        middle = path[1:-1]
        col = [Fraction(0)] * n
        col[j] = Fraction(1)
        if j == t:
            for i in range(j if known_order else n):
                if i != j:
                    col[i] = coefficient(i, (), t)
        else:
            denom = coefficient(j, middle, t)
            if not denom:
                raise ArithmeticError("zero response on a recovered shortest chain")
            for i in range(j if known_order else n):
                if i not in path:
                    before = coefficient(i, middle, t)
                    after = coefficient(i, path[:-1], t)
                    col[i] = (before - after) / denom
        columns[j] = tuple(col)
        if len(path) < k:
            for i in range(n):
                if col[i] and i not in paths:
                    paths[i] = (i,) + path
                    queue.append(i)
    return Recovery(columns, paths, len(cache), peak)
