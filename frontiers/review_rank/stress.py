"""Independent finite checks for the two public solvers. No data or SciPy needed."""
import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
from random import Random
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / name) for name in ("comparison", "evidence")]
from coupled import interval, upper_degrees
from evidence_bounds import Margins


def score(groups, a, b, utility):
    """Read the original Boolean predicate one prefix at a time."""
    def first(ranking):
        for t in sorted(set(ranking)):
            seen = {i for i, r in enumerate(ranking) if r <= t}
            if any(row <= seen for row in groups):
                return utility(t)
        raise ValueError("uncovered family")

    return first(a) - first(b)


def spec(groups, n):
    return (tuple(sorted(map(len, groups))),
            tuple(sum(i in row for row in groups) for i in range(n)))


class Calls:
    """Record external feasibility queries, including cache hits."""
    def __init__(self, key):
        self.sizes, self.degrees = key
        self.base = Margins(*key)
        self.calls = 0

    def witness(self, *args):
        self.calls += 1
        return self.base.witness(*args)


def small_examples():
    # Four items with unit column sums admit exactly three perfect matchings.
    a, b = (1, 2, 3, 4), (1, 3, 4, 5)
    families = [({0, 1}, {2, 3}), ({0, 2}, {1, 3}), ({0, 3}, {1, 2})]
    values = [score(g, a, b, lambda t: Fraction(1, t)) for g in families]
    exact = min(values), max(values)
    assert exact == interval(a, b, margins=Margins((2, 2), (1, 1, 1, 1)))
    loose = tuple(sum((Fraction(1, k) - Fraction(1, k + 1)) *
                      extreme(score(g, a, b, lambda t: int(t <= k)) for g in families)
                      for k in range(1, 5)) for extreme in (min, max))
    assert loose[0] == 0 < exact[0] < exact[1] < loose[1]

    # A changed assumption: only inclusion-minimal groups may be retained.
    # For two items with shortest row length one, each singleton must be present.
    a2, b2 = (1, 2), (2, 1)
    restricted = score(({0}, {1}), a2, b2, lambda t: Fraction(1, t))
    unrestricted = interval(a2, b2, 1)
    assert unrestricted[0] < restricted == 0 < unrestricted[1]
    return {"four_items": {"a": a, "b": b, "values": list(map(str, values)),
                           "shared": list(map(str, exact)), "separate": list(map(str, loose))},
            "two_items": {"minimal_rows_only": str(restricted),
                          "redundant_rows_allowed": list(map(str, unrestricted))}}


def run():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    seed = 20261216
    rng = Random(seed)
    utility = {1: 6, 2: 4, 3: 4, 4: 0, 5: -3}
    w = utility.__getitem__
    report = {"seed": seed, "utility": utility, "examples": small_examples(), "checks": {}}
    for n in (4, 5):
        rows = [frozenset(r) for s in range(1, n + 1) for r in combinations(range(n), s)]
        universe = frozenset(range(n))
        family = defaultdict(list)
        for count in range(1, 5):
            for group in combinations_with_replacement(rows, count):
                if frozenset.union(*group) == universe:
                    family[spec(group, n)].append(group)
        keys = [k for k, v in family.items() if len(v) > 1]
        calls = frontier = shortest = 0
        for _ in range(700):
            a, b = (tuple(rng.choice((1, 2, 3, 4, 5)) for i in range(n)) for _ in range(2))
            key = rng.choice(keys)
            model = Calls(key)
            values = [score(g, a, b, w) for g in family[key]]
            for x, y, expected in ((a, b, max(values)), (b, a, -min(values))):
                model.calls = 0
                gain, witness = upper_degrees(x, y, model, w)
                assert gain == expected == score(witness, x, y, w)
                assert spec(witness, n) == key
                assert model.calls <= len(set(a)) + len(set(b))
                calls = max(calls, model.calls)
                frontier += 1

            # Retain a first-completing row for the favored system, any shortest
            # row and U. The favored score stays fixed and the other cannot rise.
            s = rng.randint(1, n)
            values = [score([r, t, universe], a, b, w)
                      for r in rows if len(r) >= s for t in rows if len(t) == s]
            assert interval(a, b, s, w) == (min(values), max(values))
            shortest += 1
        report["checks"][n] = {"all_margin_classes": len(family),
                               "classes_with_multiple_families": len(keys),
                               "frontier_checks": frontier, "shortest_checks": shortest,
                               "max_oracle_calls_for_one_direction": calls}
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    path = HERE / "stress.json"
    raw = (json.dumps(run(), indent=2, sort_keys=True) + "\n").encode()
    if args.write:
        path.write_bytes(raw)
    if path.read_bytes() != raw:
        raise ValueError("Randomized checks changed")
    print("PASS 2800 frontier checks, 1400 shortest checks, two small examples")
