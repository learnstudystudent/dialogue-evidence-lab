"""Exhaustive, offline audit. Run python -B frontiers/antichain/verify.py."""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json

if __package__:
    from . import bounds
else:
    import bounds


def need(condition, *detail):
    if not condition:
        raise AssertionError(detail)


def subsets(n):
    return [frozenset(i for i in range(n) if mask >> i & 1) for mask in range(1 << n)]


def antichains(n):
    """Generate every subfamily independently of the proposed construction."""
    groups = subsets(n)[1:]
    universe = frozenset(range(n))
    for mask in range(1, 1 << len(groups)):
        rows = [g for i, g in enumerate(groups) if mask >> i & 1]
        if (frozenset.union(*rows) == universe
                and all(not (x <= y or y <= x) for x, y in combinations(rows, 2))):
            yield frozenset(rows)


def prefix_finish(family, ranks):
    for level in (1, 2, 3):
        prefix = {i for i, rank in enumerate(ranks) if rank <= level}
        if any(g <= prefix for g in family):
            return level
    raise AssertionError((family, ranks))


# Exhaust all nonincreasing three-level utility vectors with these values.
UTILITIES = tuple(combinations_with_replacement((2, 1, 0, -1, -2), 3))


@lru_cache(maxsize=None)
def envelope(pairs):
    # Every possible set of completion-rank pairs has the same 35 tests.
    return tuple(max(w[x-1] - w[y-1] for x, y in pairs) for w in UTILITIES)


def audit(n):
    families = tuple(antichains(n))
    ranks = tuple(product((1, 2, 3), repeat=n))
    done = {r: {f: prefix_finish(f, r) for f in families} for r in ranks}
    all_sets = subsets(n)
    feasibility = comparisons = witnesses = 0
    for s, exact in product(range(1, n + 1), (False, True)):
        allowed = [f for f in families if (min(map(len, f)) == s if exact
                                           else min(map(len, f)) >= s)]
        for x, q in product(all_sets, repeat=2):
            expected = any(any(g <= x for g in f) and all(g & q for g in f)
                           for f in allowed)
            need(bounds.feasible(n, x, q, s, exact=exact) == expected, n, x, q, s, exact)
            feasibility += 1
        for a, b in product(ranks, repeat=2):
            possible = frozenset((done[a][f], done[b][f]) for f in allowed)
            predicted = set()
            for x, y, d, i in bounds._candidates(a, b, s, exact):
                family = frozenset(bounds._witness(a, d, i))
                need(family in allowed and done[a][family] <= x and done[b][family] >= y,
                     a, b, s, exact, x, y, family)
                predicted.add((x, y))
                witnesses += 1
            need(envelope(possible) == envelope(frozenset(predicted)),
                 a, b, s, exact, possible, predicted)
            comparisons += len(UTILITIES)
            # Exercise the public API, including minimisation by swapping systems.
            def w(r):
                return 1 if r == 1 else -2
            scores = [w(x) - w(y) for x, y in possible]
            need(bounds.interval(a, b, s, w, exact=exact) == (min(scores), max(scores)),
                 a, b, s, exact, scores)
    return dict(n=n, covering_antichains=len(families), rank_pairs=len(ranks)**2,
                feasibility_checks=feasibility, utility_maxima=comparisons,
                candidate_witnesses=witnesses, api_intervals=comparisons // len(UTILITIES))


if __name__ == "__main__":
    example = ((1, 2), (4, 1), 1, lambda r: -r)
    need(bounds.upper(*example, exact=True)[0] == 0, "minimum exactly one")
    need(bounds.upper(*example, exact=False)[0] == 2, "minimum at least one")
    rows = [audit(n) for n in range(1, 5)]
    totals = {k: sum(row[k] for row in rows) for k in rows[0] if k != "n"}
    print(json.dumps(dict(by_n=rows, totals=totals), indent=2))
