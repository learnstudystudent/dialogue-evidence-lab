"""Audit the n-bit unique-minimum code from frozen input caches only.

A nonzero mask specifies the sole inclusion-minimal row. Zero means there
are at least two minimal rows. The data pass uses possible two-row assignments
and never uses the proposed closed form to generate its reference answers.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
E = HERE.parent / "evidence" / ".cache"
C = HERE.parent / "comparison" / ".cache"
MODELS = ("mistral", "multi", "bm25")
PAIRS = [(i, j, MODELS[i] + "-" + MODELS[j]) for i, j in combinations(range(3), 2)]


@lru_cache(maxsize=None)
def two_rows(page_types):
    """All feasible (X hit, Y hit) under zero code, by assigning each page.

    Keep one successful minimal row for each successful prefix. If fewer
    than two distinct rows are needed, pad with other original minima up to
    two. Failed prefixes still fail. Conversely, restore the full union by
    appending U to any incomparable pair. This cannot create a new hit.

    Each page has four possible placements: neither row, first, second, both.
    Bits 1 and 2 in failures indicate a selected page missing from X and Y.
    The last two flags certify strict set differences in both directions.
    """
    states = {(0, 0, False, False)}
    for missing in page_types:
        new = set()
        for a, b, left, right in states:
            new.add((a, b, left, right))
            new.add((a | missing, b, True, right))
            new.add((a, b | missing, left, True))
            new.add((a | missing, b | missing, left, right))
        states = new
    return frozenset((int(not (a & b & 1)), int(not (a & b & 2)))
                     for a, b, left, right in states if left and right)


def patterns(n, code, x, y):
    if code:
        return frozenset([(int(code & x == code), int(code & y == code))])
    missing = tuple(sorted(int(not x & (1 << j)) + 2 * int(not y & (1 << j))
                           for j in range(n)))
    return two_rows(missing)


def check_claim(n, code, x, y, states):
    assert states
    if code:
        assert len(states) == 1
        return
    if n == 2:
        assert states == {(int(bool(x)), int(bool(y)))}
        return
    u = (1 << n) - 1
    for a, b, swap in ((x, y, False), (y, x, True)):
        z = {(j, i) if swap else (i, j) for i, j in states}
        assert min(i for i, j in z) == int(a == u)
        assert max(i for i, j in z) == int(a != 0)
        win = bool(a & ~b) and ((u ^ b).bit_count() >= 2 or a.bit_count() >= 2)
        claimed = 1 if win else (-1 if not a and b == u else 0)
        assert max(i - j for i, j in z) == claimed, (n, a, b, z)


def exhaustive():
    report = {}
    for n in (1, 2, 3, 4):
        u = (1 << n) - 1
        # Exhaust all families of distinct nonempty rows. Repeating a row
        # would not affect coverage, minimality or any observed truth value.
        tables = defaultdict(set)
        counts = Counter()
        for mask in range(1, 1 << u):
            rows = [g for g in range(1, u+1) if mask & (1 << (g-1))]
            union = 0
            for g in rows:
                union |= g
            if union != u:
                continue
            minima = [g for g in rows if all(h == g or (g & h) != h for h in rows)]
            code = minima[0] if len(minima) == 1 else 0
            truth = tuple(int(any((x & g) == g for g in rows)) for x in range(u+1))
            tables[code].add(truth)
            counts[code] += 1
        assert set(tables) == set(range(0 if n > 1 else 1, u+1))
        checks = 0
        for code, signatures in tables.items():
            for x in range(u+1):
                for y in range(u+1):
                    direct = {(truth[x], truth[y]) for truth in signatures}
                    assert direct == patterns(n, code, x, y), (n, code, x, y)
                    check_claim(n, code, x, y, direct)
                    checks += 1
        report[str(n)] = dict(covering_families=sum(counts.values()),
                              zero_code_families=counts[0],
                              zero_code_truth_tables=len(tables.get(0, ())),
                              code_and_ordered_prefix_pairs=checks)
    return report


def decode(page):
    chars = {"LRB": "(", "RRB": ")", "LSB": "[", "RSB": "]", "COLON": ":"}
    return re.sub(r"-(LRB|RRB|LSB|RSB|COLON)-", lambda m: chars[m.group(1)], page)


def load():
    test = (E / "test.tsv").read_bytes()
    qrels = defaultdict(set)
    for line in test.decode().splitlines()[1:]:
        q, page, score = line.split("\t")
        assert score == "1" and page not in qrels[q]
        qrels[q].add(page)
    groups = {}
    for line in (E / "dev.jsonl").read_bytes().splitlines():
        data = json.loads(line)
        q = str(data["id"])
        if q in qrels:
            assert q not in groups
            rows = {frozenset(decode(t[2]) for t in g) for g in data["evidence"]}
            assert min(map(len, rows)) and frozenset.union(*rows) == qrels[q]
            groups[q] = rows
    assert len(qrels) == len(groups) == 6666
    runs = []
    for name in MODELS[:2]:
        data = json.loads((C / (name + ".json")).read_bytes())
        assert data["qrels_sha256"] == sha256(test).hexdigest()
        for q, hits in data["hits"].items():
            assert hits.keys() <= qrels[q] and len(set(hits.values())) == len(hits)
            assert all(1 <= k <= 100 for k in hits.values())
        runs.append(data["hits"])
    bm = json.loads((E / "bm25.json").read_bytes())["pool"]
    assert all(len(row) == len({p for p, _ in row}) == 100 for row in bm.values())
    runs.append({q: {p: k for k, (p, score) in enumerate(row, 1)} for q, row in bm.items()})
    assert all(run.keys() == qrels.keys() for run in runs)
    return qrels, groups, runs


def real_data():
    qrels, groups, runs = load()
    totals = Counter(zero_code_two_pages=0)
    curves = {tag: [[0] * 6 for _ in range(100)] for _, _, tag in PAIRS}
    for q, pages in qrels.items():
        n = len(pages)
        if n == 1:
            continue
        rows = groups[q]
        positions = {p: 1 << i for i, p in enumerate(sorted(pages))}
        # A unique minimal row exists exactly when the intersection is a row.
        common = frozenset.intersection(*rows)
        code = sum(positions[p] for p in common) if common in rows else 0
        minima = {g for g in rows if not any(h < g for h in rows)}
        assert bool(code) == (len(minima) == 1)
        totals["unique_minimum" if code else "zero_code"] += 1
        totals["queries"] += 1
        totals["bits"] += n
        if n == 2 and not code:
            totals["zero_code_two_pages"] += 1
        for k in range(1, 101):
            selected = [{p for p in pages if run[q].get(p, 101) <= k} for run in runs]
            visible = [sum(positions[p] for p in ss) for ss in selected]
            true = [int(any(g <= ss for g in rows)) for ss in selected]
            for i, j, tag in PAIRS:
                x, y = visible[i], visible[j]
                states = patterns(n, code, x, y)
                check_claim(n, code, x, y, states)
                assert (true[i], true[j]) in states
                values = {a - b for a, b in states}
                line = curves[tag][k-1]
                line[0] += min(values)
                line[1] += true[i] - true[j]
                line[2] += max(values)
                line[3] += int(len(values) > 1)
                line[4] += int(len({a for a, b in states}) > 1)
                line[5] += int(len({b for a, b in states}) > 1)
    assert totals["queries"] == 847 and totals["bits"] == 2118
    output = {}
    for tag, curve in curves.items():
        assert all(low <= observed <= high for low, observed, high, *_ in curve)
        left = [k for k, r in enumerate(curve, 1) if r[0] > 0]
        right = [k for k, r in enumerate(curve, 1) if r[2] < 0]
        lo, obs, hi, variable, ux, uy = curve[9]
        lowest = min(r[0] for r in curve)
        output[tag] = dict(at10=dict(low=lo, observed=obs, high=hi, variable_pairs=variable,
                                     left_uncertain=ux, right_uncertain=uy),
                           strict_winner_cutoffs=len(left) + len(right),
                           left_wins=len(left), right_wins=len(right),
                           zero_in_bounds=sum(r[0] <= 0 <= r[2] for r in curve),
                           both_signs=sum(r[0] < 0 < r[2] for r in curve),
                           min_lower=lowest,
                           min_lower_k=[k for k, r in enumerate(curve, 1) if r[0] == lowest],
                           unresolved_k=[k for k, r in enumerate(curve, 1) if r[0] <= 0 <= r[2]])
    return dict(counts=totals, depth_range=[1, 100], query_pair_cutoffs=847 * 3 * 100, pairs=output)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true")
    args = cli.parse_args()
    result = dict(exhaustive=exhaustive(), multi_page=real_data())
    path = HERE / "principal_checks.json"
    raw = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    if args.write:
        path.write_bytes(raw)
    if path.read_bytes() != raw:
        raise ValueError("Principal-mask audit changed")
    print("PASS", result["multi_page"]["counts"])
    for tag, stats in result["multi_page"]["pairs"].items():
        print(tag, stats["at10"], "decisive cutoffs", stats["strict_winner_cutoffs"])


if __name__ == "__main__":
    main()
