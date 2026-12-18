"""Independent exact finite audits. No imports of probe implementation, no writes."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter
from math import comb


def two_inputs():
    # Record 12*a0, 12*a1, 12*b0, 12*b1. Acyclicity requires b0=a0 or b1=a1.
    # All singleton coefficients in this finite family are nonzero.
    # Include reverse-orientation witnesses for slopes 1/2 and 1/3.
    grid = sorted(set(range(-48, 49, 6)) | {9, 10, 14, 15})
    models = [(a, b, x, y) for a, b in product(range(6, 37, 6), repeat=2)
              for x, y in product(grid, repeat=2) if a == x or b == y]
    hard = [(12, 12, 12, 12), (12, 12, 6, 12), (12, 12, 12, 6)]
    singles = [(1, 0, 0, 0), (0, 1, 0, 0)]
    slopes = [(0, 0, 1, 0), (0, 0, 0, 1)] + [
        (0, 0, a, sign*b) for a, b in [(1, 1), (1, 2), (1, 3), (2, 1), (3, 1)]
        for sign in (-1, 1)]
    # Empty batch, partial singleton set, no pair/rank 1/rank 2.
    # Answer spans suffice because linear combinations can be reconstructed.
    batches = [s + t for n in range(3) for s in combinations(singles, n)
               for t in [(), *((x,) for x in slopes), tuple(slopes[:2])]]
    batches.sort(key=len)
    def answer(batch, model):
        return tuple(sum(x*y for x, y in zip(p, model)) for p in batch)
    def completion(first, actual):
        a = answer(first, actual)
        possible = [m for m in models if answer(first, m) == a]
        for second in batches:
            if len({answer(second, m) for m in possible}) == len(possible):
                return len(first)+len(second)
        raise AssertionError('no completion')
    costs = [tuple(completion(first, actual) for actual in hard) for first in batches]
    assert min(map(sum, costs)) == 11 and min(map(max, costs)) == 4
    print('m=2 finite family', len(models), 'first menus', len(batches),
          'optimal hard costs', sorted(set(v for v in costs if sum(v) == 11)))


def matchings(points):
    if not points:
        yield ()
        return
    i, *rest = points
    yield from matchings(rest)
    for j in rest:
        for edges in matchings([u for u in rest if u != j]):
            yield ((i, j),) + edges


def conflicts():
    stats = Counter()
    # Enumerate every matching on each ordered complete graph. Arbitrary
    # support graphs only delete witnesses from these configurations.
    for n in range(2, 11):
        for matching in matchings(list(range(n))):
            paths = [((u, w), (w, v)) for u, v in matching for w in range(u+1, v)]
            use = Counter(edge for path in paths for edge in path)
            assert all(use[left]+use[right] <= 3 for left, right in paths)
            stats['matchings'] += 1
            stats['paths'] += len(paths)
            stats['overlaps'] += sum(c == 2 for c in use.values())
    print('degree <= 1', dict(stats))


def pivots():
    counts = Counter()
    # All DAGs consistent with the fixed order. All values active.
    # Marginalization over all h-subsets avoids any Monte Carlo error.
    for m in range(3, 7):
        edges = list(combinations(range(m), 2))
        M = len(edges)
        masks = {h: [sum(1 << v for v in s) for s in combinations(range(m), h)]
                 for h in range(1, m-1)}
        bounds = {}
        for h, piv in masks.items():
            r = m-h
            bounds[h] = len(piv) * (Q(r*r, 4)
                + Q(3*(r-1)*(m-2)*h**h, 2*(h+1)**(h+1)))
        for mask in range(1 << M):
            active = [(u, v) for k, (u, v) in enumerate(edges) if (mask >> k) & 1]
            incoming, outgoing = [0]*m, [0]*m
            for u, v in active:
                incoming[v] |= 1 << u
                outgoing[u] |= 1 << v
            # Edge unresolved only when neither endpoint nor any intermediary is selected.
            avoid = [(1 << u) | (1 << v) | (incoming[v] & outgoing[u]) for u, v in active]
            for h, piv in masks.items():
                total = sum(not (s & bad) for s in piv for bad in avoid)
                assert total <= bounds[h]
                counts['pivot_subsets'] += len(piv)
            counts['dags'] += 1
    print('without replacement', dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    two_inputs()
    conflicts()
    pivots()
