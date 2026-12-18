"""Two-order decision rules and exact evaluation, with no human data dependency."""
from __future__ import annotations

from collections import Counter
from math import comb

import numpy as np


def minimum_read(kernel):
    """Minimum conditional reversal probability per first symbol for symmetric unanimous kernels."""
    f = np.array(kernel, dtype=float)
    m = len(f)
    if (f.shape != (m, m, m) or not np.isfinite(f).all() or (f < 0).any()
            or not np.allclose(f.sum(axis=2), 1, rtol=0, atol=1e-12)
            or not np.allclose(f, f.swapaxes(0, 1), rtol=0, atol=1e-12)
            or not np.allclose(f[np.arange(m), np.arange(m)], np.eye(m), rtol=0, atol=1e-12)):
        raise ValueError("A symmetric, unanimous probability kernel is required")
    stop = np.array([min(1., 2 * min(f[x, :, x])) for x in range(m)])
    fixed = np.diag(stop)
    rest = f - (fixed[:, None, :] + fixed[None, :, :]) / 2
    mass = rest.sum(axis=2, keepdims=True)
    # Values for branches that cannot be reached are immaterial.
    after_read = np.divide(rest, mass, out=f.copy(), where=mass > 0)
    return 1 - stop, after_read


def fusion(p=1., q=0.):
    """p=P(win|win/tie), q=P(tie|opposed wins), with randomization on residual."""
    if not (0 <= p <= 1 and 0 <= q <= 1):
        raise ValueError("Probabilities out of bounds")
    f = np.zeros((3, 3, 3))
    eye = np.eye(3)
    for x in range(3):
        f[x, x] = eye[x]
    for x in (0, 1):
        f[x, 2] = f[2, x] = p * eye[x] + (1-p) * eye[2]
    f[0, 1] = f[1, 0] = [(1-q)/2, (1-q)/2, q]
    return f


def capped_ties(double, mixed, cap):
    """Unconditional expected query count, missed mixed items and cap-overflow probability."""
    if min(double, mixed, cap) < 0:
        raise ValueError("Negative counts")
    queries = missed = overflow = 0.
    for k in range(mixed + 1):
        w = comb(mixed, k) / (1 << mixed)
        available = double + k
        queries += w * min(cap, available)
        if available > cap:
            missed += w * k * (available - cap) / available
            overflow += w
    return queries, missed, overflow


def capped_conservative(stable_wins, opposed, mixed, cap):
    """Same quantities for the MT-Bench disagreement-to-tie policy."""
    if min(stable_wins, opposed, mixed, cap) < 0:
        raise ValueError("Negative counts")
    queries = missed = overflow = 0.
    for k in range(mixed + 1):
        w = comb(mixed, k) / (1 << mixed)
        critical = opposed + k
        available = stable_wins + critical
        queries += w * min(cap, available)
        if available > cap:
            missed += w * critical * (available - cap)/available
            overflow += w
    return queries, missed, overflow


def inclusion(scores, cap, threshold=-np.inf):
    """Return P(reverse i | i starts in order j) for each i,j under a hard top-B cap.

    Scores use ONLY the first call. Independent random first orders and exchangeable
    tie breaking are integrated out, with no Monte Carlo. Threshold is strict.
    """
    a = np.array(scores, dtype=float)
    n = len(a)
    if a.shape != (n, 2) or not np.isfinite(a).all() or not 0 <= cap <= n:
        raise ValueError("Expected n x 2 finite scores and a valid cap")
    answer = np.zeros_like(a)
    if cap == 0:
        return answer
    # For a focal score z each other item contributes (-, =, +) with two
    # equiprobable outcomes. The number of strictly higher items is capped at B.
    cache = {}
    for i, j in np.ndindex(a.shape):
        z = a[i, j]
        if z <= threshold:
            continue
        key = (z, np.sign(a[i, 1-j]-z))
        if key not in cache:
            relation = np.sign(a - z).astype(int)
            relation.sort(axis=1)
            values = Counter(map(tuple, relation))
            values[tuple(relation[i])] -= 1
            better = values[1, 1]
            equal = values[0, 0]
            left = cap - better
            if left <= 0:
                cache[key] = 0.
            else:
                # Row h and column e track additional higher-scored and equal items.
                nf, ne, fe = values[-1, 1], values[-1, 0], values[0, 1]
                h = np.arange(min(left, nf + fe + 1))[:, None]
                e = np.arange(ne + fe + 1)[None, :]
                prob = np.zeros((len(h), e.shape[1]))
                prob[0, 0] = 1.
                for _ in range(nf):
                    prob[1:] += prob[:-1]
                    prob *= .5
                for _ in range(ne):
                    prob[:, 1:] += prob[:, :-1]
                    prob *= .5
                for _ in range(fe):
                    nxt = np.zeros_like(prob)
                    nxt[1:] = prob[:-1]
                    nxt[:, 1:] += prob[:, :-1]
                    prob = .5 * nxt
                share = np.minimum(1., (left - h)/(1 + equal + e))
                cache[key] = float(np.sum(prob * share))
        answer[i, j] = cache[key]
    assert answer.sum() / 2 <= cap + 1e-8
    return answer


def choose_reversals(first, cap, rng):
    """Deployment helper. It sees only first verdicts and returns selected indices."""
    a = np.asarray(first)
    if a.ndim != 1 or not np.isin(a, (0, 1, 2)).all() or not 0 <= cap <= len(a):
        raise ValueError("Expected A=0, B=1 or tie=2 and a valid cap")
    candidates = np.flatnonzero(a == 2)
    return rng.choice(candidates, min(cap, len(candidates)), replace=False)


def apply_reversals(first, queried):
    """Use the remapped reverse verdict for selected first ties, preserving all others."""
    output = list(first)
    for i, y in queried.items():
        if i < 0 or i >= len(output) or output[i] != 2 or y not in (0, 1, 2):
            raise ValueError("Incomplete or invalid remapped verdict for a selected tie")
        output[i] = y
    return output

