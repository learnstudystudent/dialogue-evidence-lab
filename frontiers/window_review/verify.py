"""Independent exact-budget subset oracle. Only the solver under test is imported."""

from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from pathlib import Path
from random import Random
import sys

source = Path(__file__).resolve().parents[1] / "dialogue_history" / "windows.py"
sys.path.insert(0, str(source.parent))
from windows import solve


def check(log, rows, weights, forced, budget, priority):
    # Enumerate in priority order, retaining the first maximum.
    edges = [({(d, i) for i in range(l, r + 1)}, w) for (d, l, r), w in weights.items()]
    best, ties, tested = -1, 0, 0
    free = [x for x in priority if x not in forced]
    for extra in combinations(free, budget - len(forced)):
        take = forced.union(extra)
        score = sum(w for group, w in edges if group <= take)
        tested += 1
        if score > best:
            best, answer, ties = score, [x for x in priority if x in take], 1
        elif score == best:
            ties += 1
    actual = solve(list(rows), dict(weights), set(forced), budget, list(priority))
    if actual != (answer, best) or type(actual[1]) is not int:
        raise AssertionError((rows, weights, forced, budget, priority, (answer, best), actual))
    log["cases"] += 1
    log["subsets"] += tested
    log["tied_optima"] += ties > 1


def windows(rows):
    available = set(rows)
    return [(d, l, l + j) for d, l in rows for j in range(3)
            if all((d, k) in available for k in range(l, l + j + 1))]


def exhaustive(n):
    log = Counter()
    for breaks in product(range(3), repeat=n-1):
        rows = [(0, 0)]
        for kind in breaks:  # continuous, missing position, or new doc at next index
            d, pos = rows[-1]
            rows.append((d + (kind == 2), pos + 1 + (kind == 1)))
        keys = windows(rows)
        for vector in product(range(3 if n < 4 else 2), repeat=len(keys)):
            weights = {e: w for e, w in zip(keys, vector) if w}
            if len({(d, i) for d, a, b in weights for i in range(a, b+1)}) != n:
                continue
            log["instances"] += 1
            for priority in permutations(rows):
                for locked in range(n+1):
                    for forced in combinations(rows, locked):
                        for budget in range(locked, n+1):
                            check(log, rows[::-1], weights, set(forced), budget, priority)
    return log


def extra_cases():
    rng = Random(4915703)
    log = Counter()
    for i in range(800):
        rows = [(d, p) for d in range(3) for p in range(6)]
        rows = rng.sample(rows, rng.randrange(5, 15))
        keys = windows(rows)
        weights = {e: rng.choice([1, 2, 3, 11, 2**75 + 1]) for e in keys}
        budget = rng.randrange(len(rows)+1)
        forced = set(rng.sample(rows, rng.randrange(budget + 1)))
        check(log, rows, weights, forced, budget, rng.sample(rows, len(rows)))
    # Selection masks and objective values can both exceed machine-word size.
    rows = [(i % 2, i // 2) for i in range(80)]
    weights = {key: 2**90 for key in windows(rows)}
    for budget in (2, 78):
        check(log, rows, weights, set(), budget, rng.sample(rows, len(rows)))
    return log


def protocol_cases():
    rng = Random(1928)
    log = Counter()
    for lengths in ((20,), (10, 10), (1, 2, 6, 11), (22,), (11, 11), (1, 6, 15)):
        universe = [(d, p) for d, n in enumerate(lengths) for p in range(n)]
        anchors = rng.sample(universe, 20)
        edges = windows(universe)
        weights = Counter()
        for rank, (doc, p) in enumerate(anchors, 1):
            for length in (1, 2, 3):
                hits = [(d, l, r) for d, l, r in edges if d == doc and l <= p <= r
                        and r - l + 1 == length]
                for e in hits:
                    weights[e] += (10**6 // rank) * (4-length) * 6 // len(hits)
        rows = {(d, i) for d, l, r in weights for i in range(l, r+1)}
        priority = anchors + sorted(rows.difference(anchors))
        check(log, sorted(rows), weights, set(anchors[:3]), 10, priority)
    return log


if __name__ == "__main__":
    results = {str(n): exhaustive(n) for n in range(1, 5)}
    results["synthetic"] = extra_cases()
    results["protocol"] = protocol_cases()
    totals = {k: sum(r[k] for r in results.values()) for k in ("cases", "subsets", "tied_optima")}
    print(json.dumps(dict(module_sha256=sha256(source.read_bytes()).hexdigest(),
                          results=results, totals=totals), indent=2))
