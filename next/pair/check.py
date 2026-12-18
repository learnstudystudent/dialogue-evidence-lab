"""Verify the codec against literal truth tables. No corpus or external package is needed."""
from __future__ import annotations

from collections import Counter
import argparse
import json
from pathlib import Path
import random
from pair_codec import Codec, as_bits, bits, capacity, read_bits, ternary_decode, ternary_encode

ROOT = Path(__file__).resolve().parent


def check(condition, msg):
    if not condition:
        raise AssertionError(msg)


def rejects(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError("invalid input accepted")


def members(n, g):
    return tuple(i for i in range(n) if g >> i & 1)


def literal(rows, x):
    return int(any(g | x == x for g in rows))


def families(n):
    universe = (1 << n) - 1
    for mask in range(1, 1 << universe):
        rows = [g for g in range(1, universe + 1) if (mask >> (g - 1)) & 1]
        if not all(any(g >> i & 1 for g in rows) for i in range(n)):
            continue
        # A true candidate is minimal precisely when deleting any present bit makes it false.
        true = [x for x in range(universe + 1) if literal(rows, x)]
        atoms = [x for x in true if not any((x ^ (1 << i)) in true for i in members(n, x))]
        yield rows, atoms


def exhaustive(n):
    counts = Counter(n=n)
    costs_list = [(1,) * n, tuple(range(1, n + 1)), tuple((3, 1, 4, 2)[:n])]
    domains = []
    for weights in dict.fromkeys(costs_list):
        for b in range(sum(weights) + 2):
            xs = [x for x in range(1 << n) if sum(weights[i] for i in members(n, x)) <= b]
            for model in ("raw", "minimal"):
                codec = Codec(weights, b, model)
                domains.append((codec, xs, {}, {}))
    tranks = {}
    for rows, atoms in families(n):
        counts["all_covers"] += 1
        sets = tuple(members(n, g) for g in rows)
        if len(rows) <= 2:
            counts["raw_covers"] += 1
            t = ternary_encode(n, sets)
            decoded = ternary_decode(n, t)
            expect = tuple(sorted(members(n, g) for g in atoms))
            check(decoded == expect and tranks.setdefault(t, expect) == expect, "ternary mismatch")
            check(ternary_encode(n, sets[::-1] + sets) == t, "permutation or duplication")
        else:
            rejects(ternary_encode, n, sets)
        if len(atoms) <= 2:
            counts["minimal_covers"] += 1
        else:
            rejects(Codec((1,) * n, model="minimal").encode, sets)
            continue
        # Hidden groups can change while their visible function stays constant.
        for codec, xs, truth_to_rank, rank_to_truth in domains:
            if codec.model == "raw" and len(rows) > 2:
                continue
            values = tuple(literal(rows, x) for x in xs)
            rank = codec.encode(sets)
            counts["family_budget_model_checks"] += 1
            check(truth_to_rank.setdefault(values, rank) == rank, "one predicate maps to two ranks")
            check(rank_to_truth.setdefault(rank, values) == values, "one rank maps to two predicates")
    for codec, xs, true_map, rank_map in domains:
        counts["domains"] += 1
        size = len(true_map)
        check(size == codec.count == len(rank_map), "count mismatch")
        check(set(rank_map) == set(range(size)), "not contiguous")
        check(codec.width == bits(size), "width mismatch")
        if codec.budget >= sum(codec.weights):
            check(size == capacity(n, codec.model), "unbounded count")
        check(codec.pair_count == sum(len(codec.decode(r)) == 2 for r in rank_map), "pair cardinality")
        if codec.model == "raw":
            full = (1 << n) - 1
            partition = any(0 < x < full and full ^ x in xs for x in xs)
            check(bool(codec.pair_count) == partition, "partition equivalence")
        for rank, table in rank_map.items():
            check(codec.encode(codec.witness(rank)) == rank, "re-encoding")
            check(read_bits(as_bits(rank, size), size) == rank, "bit round trip")
            for x, actual in zip(xs, table):
                check(codec.hit(rank, members(n, x)) == actual, "candidate mismatch")
                counts["candidate_checks"] += 1
        rejects(codec.decode, size)
        rejects(codec.decode, -1)
    check(set(tranks) == set(range(capacity(n))), "ternary range")
    counts["raw_predicates_full"] = len(tranks)
    counts["minimal_predicates_full"] = capacity(n, "minimal")
    return counts


def invalid_cases():
    for weights, b in (([], 0), ([1, 0], 1), ([True], 2), ([2], -1), ([3.0], 1), ([1], 0.5)):
        rejects(Codec, weights, b)
    a = Codec([1, 1, 1])
    b = Codec([1, 1, 1], model="minimal")
    for case in ([], [()], [(1, 2)], [(0, 1, 3)], [(-1, 0, 1, 2)], [(False, 1, 2)],
                 [(0,), (1,), (2,)]):
        for c in (a, b):
            rejects(c.encode, case)
    excess = [(0,), (1,), (0, 1, 2)]
    rejects(a.encode, excess)
    rank = b.encode(excess)
    check(b.decode(rank) == ((0,), (1,)), "invisible redundant item")
    check(b.hit(rank, [0]) and not b.hit(rank, [2]), "minimal counterexample")
    rejects(Codec([3], 2).hit, 0, [0])
    rejects(read_bits, "1111", 13)
    rejects(read_bits, "00", 13)
    rejects(as_bits, 13, 13)
    rejects(ternary_decode, 3, 13)
    check(as_bits(0, 1) == "" and read_bits("", 1) == 0, "zero-bit case")
    return "passed"


def sample():
    rng = random.Random(20261216)
    stats = Counter()
    for n in (5, 9, 17, 31, 57):
        for weighted in (True, False):
            weights = tuple(rng.randint(1, 4) if weighted else 1 for _ in range(n))
            for budget in (0, sum(weights) // 3, sum(weights) // 2, sum(weights) - 1, sum(weights)):
                for name in ("raw", "minimal"):
                    c = Codec(weights, budget, name)
                    stats["domains"] += 1
                    for r in [0, c.count - 1] + [rng.randrange(c.count) for _ in range(32)]:
                        check(c.encode(c.witness(r)) == r, "sample inversion")
                        check(read_bits(as_bits(r, c.count), c.count) == r, "sample bit width")
                        if name == "raw" and budget == sum(weights):
                            t = ternary_encode(n, c.witness(r))
                            check(ternary_decode(n, t) == c.decode(r), "sample ternary")
                        stats["round_trips"] += 1
    return stats


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    report = dict(invalid_cases=invalid_cases(), exhaustive=[exhaustive(n) for n in range(1, 5)],
                  seeded=sample())
    raw = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    path = ROOT / "checks.json"
    if args.write:
        path.write_bytes(raw)
    else:
        check(path.read_bytes().replace(b"\r\n", b"\n") == raw, "saved verification mismatch")
    print("PASS", json.dumps(report, separators=(",", ":")))


if __name__ == "__main__":
    main()
