"""Independent exhaustive oracle. No data, network or nonstandard packages needed."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from functools import reduce
from operator import or_
from pathlib import Path
import json

from certificates import find_swap, nested
from evidence_bounds import Margins, Roles, qrels_bounds


def bits(x):
    return frozenset(j for j in range(x.bit_length()) if x & 1 << j)


def truth(mask_groups, n):
    return tuple(int(any(g & a == g for g in mask_groups)) for a in range(1 << n))


def check_bounds(functions, items, callback, key):
    for i, j in product(range(len(items)), repeat=2):
        possible = {f[i] - f[j] for f in functions}
        want = (min(possible), max(possible))
        got = callback(items[i], items[j])
        assert got == want, (key, i, j, got, want)
    return len(items) ** 2


def check(n, m_limit, stats):
    all_rows = range(1, 1 << n)
    items = list(map(bits, range(1 << n)))
    functions_by_size = defaultdict(set)
    checked_predicates = set()
    # Unbounded row count, all possible SETS of distinct rows, for qrels bounds.
    # Duplicates never affect union, minimum row size or any success predicate.
    for mask in range(1, 1 << len(all_rows)):
        rows = tuple(g for g in all_rows if mask & 1 << (g - 1))
        if reduce(or_, rows) != (1 << n) - 1:
            continue
        f = truth(rows, n)
        functions_by_size[min(g.bit_count() for g in rows)].add(f)
        roles = Roles.encode(tuple(map(bits, rows)))
        assert tuple(roles.score(a) for a in items) == f
        rebuilt = tuple(sum(1 << j for j in g) for g in roles.decode())
        assert truth(rebuilt, n) == f
        stats['all_families_checked_for_roles'] += 1
        if f not in checked_predicates:
            checked_predicates.add(f)
            # Minimize independently by inspecting the entire truth table.
            minsets = {bits(i) for i, yes in enumerate(f)
                       if yes and all(not f[i ^ (1 << j)] for j in bits(i))}
            for k in range(1, n + 1):
                active = frozenset(g for g in minsets if len(g) <= k)
                threshold = nested(active)
                if threshold is not None:
                    assert threshold.verify(active, k)
                    assert all(threshold.score(a) == f[i] for i, a in enumerate(items)
                               if len(a) <= k)
                    stats['nested_threshold_checks'] += 1
                else:
                    original = tuple(map(bits, rows))
                    swap = find_swap(original, active)
                    if swap is None:
                        stats['outside_both_certificate_classes'] += 1
                    else:
                        assert swap.verify(original, k)
                        for sign, pair in ((1, (swap.left, swap.right)),
                                           (0, (swap.new_left, swap.new_right))):
                            assert all(f[sum(1 << j for j in g)] == sign for g in pair)
                        stats['nonadditive_swap_checks'] += 1
    all_f = set.union(*functions_by_size.values())
    stats['union_pair_checks'] += check_bounds(
        all_f, items, lambda a, b: qrels_bounds(n, a, b), n)
    for s, functions in functions_by_size.items():
        stats['union_min_size_pair_checks'] += check_bounds(
            functions, items, lambda a, b: qrels_bounds(n, a, b, s), (n, s))

    # Independent multiset enumeration. Group using raw bit counts, not Margins.of.
    buckets = defaultdict(list)
    for m in range(1, m_limit + 1):
        for rows in combinations_with_replacement(all_rows, m):
            if reduce(or_, rows) != (1 << n) - 1:
                continue
            key = (tuple(sorted(g.bit_count() for g in rows)),
                   tuple(sum((g >> j) & 1 for g in rows) for j in range(n)))
            buckets[key].append((rows, truth(rows, n)))
    stats['margin_signatures'] += len(buckets)
    for key, entries in buckets.items():
        model = Margins(*key)
        functions = {f for _, f in entries}
        for rows, _ in entries:
            instance = tuple(map(bits, rows))
            assert Margins.of(instance) == model
            assert model.function_ambiguous(instance) == (len(functions) > 1), (key, rows)
            stats['global_ambiguity_checks'] += 1
        for i, a in enumerate(items):
            possible = {f[i] for f in functions}
            assert model.single(a) == (min(possible), max(possible))
            stats['margin_single_checks'] += 1
        stats['margin_pair_checks'] += check_bounds(functions, items, model.paired, key)
        # Validate every explicit witness where a joint win is feasible.
        for i, j in product(range(len(items)), repeat=2):
            if not any(f[i] > f[j] for f in functions):
                continue
            w = model.witness(items[i], items[j])
            assert w is not None and Margins.of(w) == model
            assert any(row <= items[i] for row in w) and all(row - items[j] for row in w)
            stats['margin_joint_witness_checks'] += 1


def main():
    if not __debug__:
        raise RuntimeError('Run without -O to keep the assertions enabled')
    stats = Counter()
    for n in range(1, 5):
        check(n, 4, stats)
    a, b, c = map(bits, (3, 5, 12))
    model = Margins.of((a, c))
    assert model.paired(a, b) == (-1, 1)
    assert model.single(a) == model.single(c) == (0, 1)
    assert model.paired(a, c) == (0, 0)
    # A new minimal row can appear without any old minimal row ever disappearing.
    example = tuple(map(bits, (1, 1, 2, 2, 5, 10)))
    model = Margins.of(example)
    assert model.single(bits(1)) == model.single(bits(2)) == (1, 1)
    assert model.function_ambiguous(example)
    assert model.single(bits(12)) == (0, 1)
    # Majority of three is a threshold that neither sufficient class detects.
    majority = frozenset(map(bits, (3, 5, 6)))
    assert nested(majority) is None and find_swap(majority, majority) is None
    output = dict(status="PASS", n_range=[1, 4], rows_for_fixed_margins=[1, 4],
                  rows_for_union_and_roles="all subset families", **stats)
    summary = json.dumps(output, indent=2, sort_keys=True) + '\n'
    Path(__file__).with_name("checks.json").write_text(summary, encoding="utf-8")
    print(summary)


if __name__ == "__main__":
    main()
