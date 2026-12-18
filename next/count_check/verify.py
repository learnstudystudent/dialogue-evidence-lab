"""Independent checks for weighted intervals. No project imports or source data."""
import argparse
from collections import Counter
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
import random


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def contiguous(group):
    lo = group & -group
    return group > 0 and (group + lo).bit_count() == 1


def true_atoms(table):
    # A true input is minimal iff all its one-bit deletions are false.
    return frozenset(x for x in table if all(not (x & (1 << i)) or x ^ (1 << i) not in table
                                            for i in range(x.bit_length())))


def cover_predicates(n):
    u = (1 << n) - 1
    tables = set()
    covers = 0
    for selector in range(1, 1 << u):
        family = [g for g in range(1, u + 1) if (selector >> (g - 1)) & 1]
        if not all(any(g & (1 << i) for g in family) for i in range(n)):
            continue
        covers += 1
        tables.add(frozenset(x for x in range(u + 1) if any((x | g) == x for g in family)))
    return covers, tables


def caps(costs, budget):
    n = len(costs)
    return tuple(max(j for j in range(i, n + 1) if sum(costs[i:j]) <= budget) for i in range(n))


def sequence_atoms(costs, budget):
    """Literal enumeration of nondecreasing endpoints. Reconstruct by maximal intervals."""
    n = len(costs)
    bounds = caps(costs, budget)
    for end in product(*(range(i, cap + 1) for i, cap in enumerate(bounds))):
        if tuple(sorted(end)) != end:
            continue
        ideal = {((1 << j) - (1 << i)) for i, stop in enumerate(end) for j in range(i + 1, stop + 1)}
        if not ideal and sum(costs) <= budget:
            continue
        maximal = frozenset(g for g in ideal if not any(h != g and (h | g) == h for h in ideal))
        # Recover row endpoints from the downward closure of maximal intervals.
        recovered = tuple(max([i] + [g.bit_length() for g in maximal if g & (1 << i)])
                          for i in range(n))
        require(recovered == end, "endpoint reconstruction")
        yield maximal


def endpoint_chains(costs, budget):
    """Count chains with strictly increasing starts and ends without using the row caps."""
    n = len(costs)
    tails = {}
    for i in range(n):
        price = 0
        for j in range(i, n):
            price += costs[j]
            if price > budget:
                break
            tails[i, j] = 1 + sum(total for (a, b), total in tails.items() if a < i and b < j)
    return sum(tails.values()) + int(sum(costs) > budget)


def determinant(matrix):
    """Exact Bareiss elimination. Leading minors here count positive path families."""
    a = [row[:] for row in matrix]
    last = 1
    for i in range(len(a) - 1):
        pivot = a[i][i]
        require(pivot > 0, "zero leading principal minor")
        for j in range(i + 1, len(a)):
            for k in range(i + 1, len(a)):
                q, r = divmod(pivot * a[j][k] - a[i][k] * a[j][i], last)
                require(r == 0, "nonintegral Bareiss pivot")
                a[j][k] = q
        last = pivot
    return a[-1][-1]


def lgv(costs, budget):
    def ways(top, choose):
        return comb(top, choose) if 0 <= choose <= top else 0
    n = len(costs)
    a = [[ways(end - j + 1, j - i + 1) for j in range(n)]
         for i, end in enumerate(caps(costs, budget))]
    return determinant(a) - int(sum(costs) <= budget)


def dyck(n, budget):
    """Count walks with ±1 increments. The empty ideal is removed when U is affordable."""
    bound = min(n + 1, budget + 1)
    h = [1] + [0] * bound
    for _ in range(2 * (n + 1)):
        h = [a + b for a, b in zip([0] + h[:-1], h[1:] + [0])]
    return h[0] - int(n <= budget)


def literal_dyck(n):
    """Enumerate all words, validate bijection before discarding the empty ideal."""
    m = n + 1
    heights = Counter()
    for positions in combinations(range(2 * m), m):
        before = tuple(t - j for j, t in enumerate(positions))
        if any(d > j for j, d in enumerate(before)):
            continue
        end = tuple(n - d for d in reversed(before[1:]))
        require(all(i <= e <= n for i, e in enumerate(end)) and sorted(end) == list(end), "Dyck inverse")
        height = max(j + 1 - d for j, d in enumerate(before))
        require(height == 1 + max(e - i for i, e in enumerate(end)), "Dyck height")
        heights[height] += 1
    require(sum(heights.values()) == comb(2 * m, m) // (m + 1), "Catalan count")
    return heights


def truth_check(n):
    covers, tables = cover_predicates(n)
    u = (1 << n) - 1
    stats = Counter(n=n, covering_families=covers, full_predicates=len(tables))
    min_tables = [(t, true_atoms(t)) for t in tables]
    for costs in product((1, 2, 3), repeat=n):
        charges = [sum(w for i, w in enumerate(costs) if x & (1 << i)) for x in range(u + 1)]
        for b in range(sum(costs) + 2):
            allowed = frozenset(x for x, cost in enumerate(charges) if cost <= b)
            observable = set()
            for table, atoms in min_tables:
                projection = table & allowed
                visible = true_atoms(projection)
                require(visible == atoms & allowed, "budget projected atoms")
                if all(map(contiguous, visible)):
                    observable.add(projection)
            observed = {true_atoms(t) for t in observable}
            expected = list(sequence_atoms(costs, b))
            require(len(expected) == len(observable) == len(set(expected)), "not bijective")
            require(set(expected) == observed, "different minimal predicates")
            require(len(expected) == endpoint_chains(costs, b) == lgv(costs, b), "chain or determinant")
            for candidate in expected:
                family = candidate | {u}
                rebuilt = frozenset(x for x in allowed if any(g & x == g for g in family))
                require(rebuilt in observable and true_atoms(rebuilt) == candidate, "witness failure")
                stats["witnesses"] += 1
            stats["cost_budget_cases"] += 1
            stats["predicate_projections"] += len(tables)
    return stats


def larger_tests():
    rng = random.Random(20261216)
    stats = Counter()
    for n in range(1, 25):
        heights = literal_dyck(n) if n <= 8 else {}
        if heights:
            stats["dyck_paths"] += sum(heights.values())
        for b in range(n + 2):
            c = endpoint_chains([1] * n, b)
            require(c == lgv([1] * n, b) == dyck(n, b), "unit weights")
            if heights:
                require(c == sum(v for h, v in heights.items() if h <= b + 1) - int(n <= b),
                        "height ceiling")
            stats["unit_cases"] += 1
        for _ in range(20):
            weights = [rng.randint(1, 100) for _ in range(n)]
            b = rng.randrange(sum(weights) + 2)
            require(lgv(weights, b) == endpoint_chains(weights, b), "sampled irregular weights")
            stats["weighted_seeded_cases"] += 1
    return stats


def boundaries():
    _, tables = cover_predicates(3)
    allowed = frozenset(x for x in range(8) if x.bit_count() <= 2)
    projected = {t & allowed for t in tables}
    valid = {t for t in projected if all(map(contiguous, true_atoms(t)))}
    # At n=3 and B=2, the only true candidate of F={{1,3},U} is itself disconnected.
    require(frozenset({0b101}) in projected - valid, "counterexample lost")
    require(len(valid) == 13 and len(projected) == 18, "counterexample totals")
    # The same original family at B=1 is allowed. Its observable rule is identically false.
    narrowed = frozenset({0b101, 0b111}) & frozenset({0, 1, 2, 4})
    require(not narrowed and not true_atoms(narrowed), "invisible minimum")
    examples = [
        ((1,), 0, 1), ((1,), 1, 1), ((5,), 4, 1), ((5,), 5, 1),
        ((1, 1, 1), 0, 1), ((1, 1, 1), 1, 8), ((1, 1, 1), 2, 13),
        ((1, 1, 1), 3, 13), ((1, 2, 1), 2, 8), ((1, 1, 2), 2, 10),
        ((3, 1, 3), 2, 2), ((1, 50, 1), 2, 4)]
    cases = []
    for weights, b, expected in examples:
        require(endpoint_chains(weights, b) == lgv(weights, b) == expected, "boundary")
        cases.append(dict(costs=weights, budget=b, caps=caps(weights, b), count=expected))
    return dict(three_items_budget_two=dict(unrestricted=len(projected), interval=len(valid)),
                cases=cases)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    report = dict(exhaustive=[truth_check(n) for n in range(1, 5)], other=larger_tests(),
                  boundary=boundaries())
    output = Path(__file__).with_name("counts.json")
    data = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    if args.write:
        output.write_bytes(data)
    else:
        require(output.read_bytes().replace(b"\r\n", b"\n") == data, "saved result mismatch")
    print("PASS", report["exhaustive"], report["other"])


if __name__ == "__main__":
    main()
