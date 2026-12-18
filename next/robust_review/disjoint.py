"""Exact width-three minimax regret with disjoint isolation branches.

Public API: minimize(base, delta, cost, k=10, cap=None).
All masses, costs and budgets are integers. For the canonical end-indexed
table, base[r, j] is interval [r-j,r] with j=0,1,2. delta[i] is the minimum
of the two adjacent pair masses, with zero boundary entries.
"""
from numbers import Integral
from typing import NamedTuple
import numpy as np
from numba import njit


class Result(NamedTuple):
    optimum: int
    selected: np.ndarray
    nodes: int


class Details(NamedTuple):
    optimum: int
    selected: np.ndarray
    nodes: int
    fixed_rival_pruned: int


def require(ok, note):
    if not ok:
        raise AssertionError(note)


def _amount(x, name):
    if isinstance(x, (bool, np.bool_)) or not isinstance(x, Integral) or x < 0:
        raise ValueError(name + " must be a nonnegative integer")
    return int(x)


def _vector(data, shape, name):
    a = np.asarray(data)
    if a.shape != shape or a.dtype.kind not in "iu" or np.any(a < 0):
        raise ValueError("expected nonnegative integer array for " + name)
    if sum(map(int, a.flat)) > 2**58:
        raise OverflowError("unsupported integer magnitude")
    return np.ascontiguousarray(a, dtype=np.int64)


def _inputs(base, delta, cost, k, cap):
    raw = np.asarray(base)
    if raw.ndim != 2 or raw.shape[1] != 3 or len(raw) == 0:
        raise ValueError("base must have shape [n,3] for positive n")
    n = len(raw)
    a = _vector(raw, (n, 3), "base")
    d = _vector(delta, (n,), "delta")
    c = _vector(cost, (n,), "cost")
    if a[0, 1] or np.any(a[:2, 2]) or np.any((a[:-1, 0] > 0) & (a[1:, 2] > 0)):
        raise ValueError("table is not in canonical FIFO form")
    expected = np.zeros(n, np.int64)
    if n > 2:
        expected[1:-1] = np.minimum(a[1:-1, 1], a[2:, 1])
    if not np.array_equal(expected, d):
        raise ValueError("delta does not describe this base")
    k = min(n, _amount(k, "k"))
    if cap is not None:
        cap = _amount(cap, "cap")
    if cap is None or cap >= int(np.sort(c)[n-k:].sum()):
        return a, d, np.zeros_like(c), k, 0
    # Preserve infeasible items and compress a common nonzero cost divisor.
    affordable = c <= cap
    factor = int(np.gcd.reduce(c[affordable], initial=0))
    if factor == 0:
        return a, d, (~affordable).astype(np.int64), k, 0
    normalized = np.where(affordable, c // factor, cap // factor + 1)
    return a, d, normalized, k, cap // factor


@njit
def _score(table, x):
    total = 0
    for i in range(len(x)):
        if x[i]:
            total += table[i, 0]
            if i and x[i-1]:
                total += table[i, 1]
                if i >= 2 and x[i-2]:
                    total += table[i, 2]
    return total


@njit
def pack(base, reward, costs, cap, req, ban, k):
    n = len(costs)
    # 0 free, +1 selected, -1 excluded.
    demand = np.zeros(n, np.int8)
    mask = np.zeros(n, np.bool_)
    for i in range(n):
        if req[i]:
            if ban[i] or (i and req[i-1]):
                return -1, mask
            demand[i] = 1
            if i:
                demand[i-1] = -1
            if i+1 < n:
                demand[i+1] = -1
    trace = np.empty((n, 3, k+1, cap+1), np.int8)
    prev = np.full((3, k+1, cap+1), -1, np.int64)
    now = np.empty_like(prev)
    prev[0, 0, 0] = 0
    for i in range(n):
        now.fill(-1)
        for j in range(min(k, i)+1):
            for v in range(cap+1):
                p, q, r = prev[0, j, v], prev[1, j, v], prev[2, j, v]
                if demand[i] != 1:
                    closing = -1
                    if i and q >= 0 and not ban[i-1]:
                        closing = q + reward[i-1]
                    top = max(p, closing, r)
                    now[0, j, v] = top
                    trace[i, 0, j, v] = 0 if top == p else (1 if top == closing else 2)
                fee = v + costs[i]
                if demand[i] == -1 or j == k or fee > cap:
                    continue
                if p >= 0:
                    now[1, j+1, fee] = p + base[i, 0]
                    trace[i, 1, j+1, fee] = 0
                if q >= 0 or r >= 0:
                    triple = r + base[i, 2] if r >= 0 else -1
                    now[2, j+1, fee] = max(q, triple) + base[i, 0] + base[i, 1]
                    trace[i, 2, j+1, fee] = 1 if q >= triple else 2
        prev, now = now, prev
    for j in range(k + 1):
        for v in range(cap + 1):
            if prev[1, j, v] >= 0:
                prev[1, j, v] = -1 if ban[n-1] else prev[1, j, v] + reward[n-1]
    idx = prev.argmax()
    fee = idx % (cap + 1)
    j = (idx // (cap + 1)) % (k + 1)
    state = idx // ((cap + 1) * (k + 1))
    best = prev[state, j, fee]
    if best < 0:
        return -1, mask
    for i in range(n-1, -1, -1):
        old = trace[i, state, j, fee]
        if state:
            mask[i] = True
            fee -= costs[i]
            j -= 1
        state = old
    if fee or j or state:
        raise ArithmeticError("branch reconstruction")
    return best, mask


def isolation(x):
    return x & ~np.r_[False, x[:-1]] & ~np.r_[x[1:], False]


def minimize_detailed(base, delta, cost, k=10, cap=None):
    """Return the exact integer optimum, one feasible attaining mask and node diagnostics."""
    fifo, delta, costs, k, cap = _inputs(base, delta, cost, k, cap)
    n = len(fifo)
    blank = np.zeros(n, bool)
    no_bonus = np.zeros(n, np.int64)

    def risk(x):
        payoff, y = pack(fifo, delta * ~isolation(x), costs, cap, blank, blank, k)
        return int(payoff - _score(fifo, x)), y
    _, picked = pack(2 * fifo, delta, costs, cap, blank, blank, k)
    best = risk(picked)[0]
    pending = [(blank, blank)]
    nodes = pruned = 0
    while pending and best:
        req, ban = pending.pop()
        nodes += 1
        b, x = pack(fifo, no_bonus, costs, cap, req, ban, k)
        if b < 0:
            continue
        require(np.all(isolation(x)[req]) and not np.any(isolation(x)[ban]), "partition violated")
        require(b == _score(fifo, x), "node score")
        r, y = risk(x)
        if r < best:
            best, picked = r, x
        if not best:
            break
        # Bound the whole partition with the same fixed rival. Reoptimize the
        # defender for this rival, allowing all defenses in this partition.
        winning = delta * isolation(y)
        target = int(_score(fifo, y) + winning.sum())
        defense = pack(fifo, winning, costs, cap, req, ban, k)[0]
        if target - defense >= best:
            pruned += 1
            continue
        # Every better action must introduce isolated positions with total
        # reward > r - best. Partition by the first such position.
        allowed = (winning > 0) & ~isolation(x) & ~ban
        ids = sorted(map(int, np.flatnonzero(allowed)), key=lambda i: (-int(delta[i]), i))
        remaining = sum(int(delta[i]) for i in ids)
        children = []
        inherited = ban.copy()
        for i in ids:
            if remaining <= r - best:
                break
            remaining -= int(delta[i])
            new = req.copy()
            new[i] = True
            if new.sum() <= k and int(costs[new].sum()) <= cap and not (new[1:] & new[:-1]).any():
                children.append((new, inherited.copy()))
            inherited[i] = True
        require(children, "an improving partition must have at least one child")
        pending.extend(reversed(children))
    require(risk(picked)[0] == best, "optimal witness")
    require(picked.sum() <= k and int(costs[picked].sum()) <= cap, "returned infeasible mask")
    return Details(int(best), picked, int(nodes), int(pruned))


def minimize(base, delta, cost, k=10, cap=None):
    """Return Result(optimum, selected, nodes). Inputs are never mutated."""
    result = minimize_detailed(base, delta, cost, k, cap)
    return Result(result.optimum, result.selected, result.nodes)
