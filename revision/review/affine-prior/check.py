"""CPU-only exact checks of the determinant reduction and the path expansion.

From the workspace root run python -B review/affine-prior/check.py.
No file writes. Independent raw-DAG oracle, no external dependencies.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from engine.separator import minimal_supports, separate, world

SEED = 16122026
rng = Random(SEED)


def powerset(xs):
    return [frozenset(s) for n in range(len(xs)+1) for s in combinations(sorted(xs), n)]


def det(rows):
    """Laplace expansion. Exact, tiny matrices only."""
    if not rows:
        return 1
    return sum((-1)**k * x * det([r[:k] + r[k+1:] for r in rows[1:]])
               for k, x in enumerate(rows[0]) if x)


def evaluate(model, pins):
    order, b, edges = model
    y = {}
    for j in order:
        y[j] = pins[j] if j in pins else b[j]+sum(
            (y[i]-b[i])*a for i, a in edges[j].items())
    return y


def total(model):
    order, b, _ = model
    return {(i, j): x-b[j] for i in order
            for j, x in evaluate(model, {i: b[i]+1}).items()}


def minor(model, H, t, pins):
    assert t not in pins
    _, b, _ = model
    names = sorted(pins)
    rows = [[H[i, j] for j in names+[t]] for i in names]
    return det(rows + [[b[i]-pins[i] for i in names]+[b[t]]])


def path_term(model, H, t, pins):
    order, b, _ = model
    if not pins:
        return b[t]
    path = [j for j in order if j in pins]+[t]
    return ((-1)**(len(pins)-1) * (pins[path[0]]-b[path[0]])
            * prod(H[i, j] for i, j in zip(path, path[1:])))


def compare(pair, ts, allowed, levels, cost):
    hs = [total(m) for m in pair]
    sets = powerset(allowed)
    hits = set()
    count = 0
    # For each fixed assignment, compute the inverse subset transform
    # of the intervention responses and compare with one path per subset.
    for flip in [None]+sorted(allowed):
        u = {i: levels[i][i == flip] for i in allowed}
        cache = {}
        for s in sets:
            pins = {i: u[i] for i in s}
            a, b = (evaluate(m, pins) for m in pair)
            if any(a[t] != b[t] for t in ts):
                hits.add(s)
            for k, v in enumerate((a, b)):
                for t in ts:
                    if t in s:
                        assert v[t] == u[t]
                        continue
                    assert v[t] == minor(pair[k], hs[k], t, pins)
                    delta = v[t] - sum(cache[k, t, r] for r in sets if r < s)
                    assert delta == path_term(pair[k], hs[k], t, pins)
                    cache[k, t, s] = delta
                    count += 1
    mins = {s for s in hits if not any(r < s for r in hits)}
    worlds = [world(b, p) for _, b, p in pair]
    assert set(minimal_supports(*worlds, ts, editable=allowed)) == mins
    witness = separate(*worlds, ts, editable=allowed, levels=levels, costs=cost)
    assert (witness is None) == (not mins)
    if witness is None:
        return count, -1
    assert witness.support in mins
    assert (witness.cost, len(witness.support)) == min(
        (sum(cost[i] for i in s), len(s)) for s in mins)
    assert witness.trials <= 2
    pins = dict(witness.assignments)
    assert all(x in levels[i] for i, x in pins.items())
    a, b = (evaluate(m, pins) for m in pair)
    assert a[witness.path[-1]] != b[witness.path[-1]]
    return count, len(witness.support)


def cases():
    for _ in range(180):
        names = list('abcdef'[:rng.randint(1, 6)])
        ts = rng.sample(names, rng.randint(1, min(len(names), 2)))
        allow = rng.sample(names, rng.randint(0, len(names)))
        base = {i: rng.randint(-2, 2) for i in names}
        pair = []
        for k in range(2):
            order = rng.sample(names, len(names))
            b = dict(base)
            if k and rng.randrange(2):
                b[rng.choice(names)] += 1
            p = {j: {i: rng.choice([-2, -1, 0, 0, 1, 2, Q(1, 3)])
                     for i in order[:h]} for h, j in enumerate(order)}
            pair.append((order, b, p))
        levels = {i: (base[i], base[i]+Q(3, 2)) for i in allow}
        cost = {i: Q(rng.randint(0, 4), 2) for i in allow}
        yield pair, ts, allow, levels, cost
    # Force long witnesses. Direct weights are I - (I+N)^(-1), so
    # only consecutive edges survive in total effects H = I+N.
    for n in range(2, 7):
        for kind in ['base', 'edge']:
            names = list('abcdef'[:n])
            allow = names[:-1]
            pair = []
            for k in range(2):
                b = dict.fromkeys(names, 0)
                b[names[0]] = k if kind == 'base' else 0
                p = {j: {i: (-1)**(h-g-1)*(1+(k if g == 0 and kind == 'edge' else 0))
                         for g, i in enumerate(names[:h])} for h, j in enumerate(names)}
                pair.append((names, b, p))
            yield pair, names[-1:], allow, dict.fromkeys(allow, (0, 1)), dict.fromkeys(allow, 0)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Do not disable assertions')
    from collections import Counter
    results = [compare(*test) for test in cases()]
    print('seed', SEED, 'pairs', len(results), 'minor/path checks', sum(c for c, _ in results))
    print('minimum-price support sizes (-1 means equivalent)',
          dict(sorted(Counter(n for _, n in results).items())))
