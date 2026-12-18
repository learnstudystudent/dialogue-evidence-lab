"""Independent fixed-prefix audit using all admissible rows and exact hit patterns.

Only standard-library imports. Reads existing frozen caches and two aggregate
files, never uses project code to generate the reference answers.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
COMP = HERE.parent / "comparison"
EV = HERE.parent / "evidence" / ".cache"
MODELS = ("mistral", "multi", "bm25")
PAIRS = tuple((i, j, MODELS[i] + "-" + MODELS[j]) for i, j in combinations(range(3), 2))
NAMES = ("binary", "one_bit_per_query", "shortest", "required", "sufficient")
FIELDS = ["difference_low", "difference_high", "actual_difference", "variable_pairs",
          "mistral_uncertain", "multi_uncertain", "bm25_uncertain"]


def title(page):
    for token, replacement in (("LRB", "("), ("RRB", ")"), ("LSB", "["),
                               ("RSB", "]"), ("COLON", ":")):
        page = page.replace("-" + token + "-", replacement)
    return page


def inputs():
    tsv = (EV / "test.tsv").read_bytes()
    qrels = {}
    for line in tsv.decode().splitlines()[1:]:
        q, p, score = line.split("\t")
        assert score == "1" and p not in qrels.setdefault(q, set())
        qrels[q].add(p)
    groups = {}
    for line in (EV / "dev.jsonl").read_bytes().splitlines():
        record = json.loads(line)
        q = str(record["id"])
        if q in qrels:
            assert q not in groups
            groups[q] = [{title(entry[2]) for entry in g} for g in record["evidence"]]
            assert min(map(len, groups[q])) and set.union(*groups[q]) == qrels[q]
    assert len(groups) == len(qrels) == 6666
    runs = []
    for m in MODELS[:2]:
        obj = json.loads((COMP / ".cache" / (m + ".json")).read_bytes())
        assert obj["qrels_sha256"] == sha256(tsv).hexdigest()
        for q, hits in obj["hits"].items():
            assert hits.keys() <= qrels[q] and len(set(hits.values())) == len(hits)
            assert all(1 <= t <= 100 for t in hits.values())
        runs.append(obj["hits"])
    pool = json.loads((EV / "bm25.json").read_bytes())["pool"]
    assert all(len({p for p, v in row}) == len(row) == 100 for row in pool.values())
    runs.append({q: {p: k for k, (p, _) in enumerate(row, 1)} for q, row in pool.items()})
    assert all(r.keys() == qrels.keys() for r in runs)
    return qrels, groups, runs


def row_status(row, prefixes):
    return sum(1 << i for i, prefix in enumerate(prefixes) if row & prefix == row)


@lru_cache(maxsize=None)
def possible(u, required, sufficient, shortest, prefixes):
    """Recover the entire possible set of joint three-system Boolean patterns.

    For each proposed pattern retain ALL eligible rows that never hit a
    designated failing prefix. If any compatible family realizes the pattern,
    enlarging it this way preserves its union, the requested metadata and
    the hit pattern. Conversely a passing maximal family is itself a witness.
    Each bucket stores the union, intersection, singleton mask and minimum
    size for all its rows, which share a three-bit retrieval status.
    """
    bins = [[[0, u, 0, u + 1] for _ in range(8)] for _ in NAMES]
    for row in range(1, u + 1):
        size = row.bit_count()
        singleton = row if size == 1 else 0
        mask = row_status(row, prefixes)
        eligible = (True, size >= 2 or shortest == 1, size >= shortest,
                    row & required == required, singleton & ~sufficient == 0)
        for buckets, ok in zip(bins, eligible):
            if ok:
                stats = buckets[mask]
                stats[0] |= row
                stats[1] &= row
                stats[2] |= singleton
                stats[3] = min(stats[3], size)
    output = {}
    for name, buckets in zip(NAMES, bins):
        states = []
        for target in range(8):
            covered = alone = hits = 0
            common, floor = u, u + 1
            for mask, (union, intersection, ones, smallest) in enumerate(buckets):
                if not union or mask & ~target:
                    continue
                covered |= union
                common &= intersection
                alone |= ones
                floor = min(floor, smallest)
                hits |= mask
            meta = {"binary": True, "required": common == required,
                    "sufficient": alone == sufficient, "shortest": floor == shortest,
                    "one_bit_per_query": (floor == 1) == (shortest == 1)}
            if covered == u and hits == target and meta[name]:
                states.append(tuple((target >> i) & 1 for i in range(3)))
        assert states
        uncertain = [int(len({s[i] for s in states}) > 1) for i in range(3)]
        ranges = {}
        for i, j, tag in PAIRS:
            values = {s[i] - s[j] for s in states}
            ranges[tag] = (min(values), max(values))
            if name in ("required", "sufficient"):
                for x, y in ((i, j), (j, i)):
                    individual = any(s[x] for s in states) and any(not s[y] for s in states)
                    claim = individual and bool(prefixes[x] & ~prefixes[y])
                    assert claim == any(s[x] and not s[y] for s in states)
        output[name] = ranges, uncertain, states
    return output


def examples():
    cases = [([3, 5], 3, 6, "required"), ([1, 2, 7], 1, 4, "sufficient")]
    results = {}
    def letters(mask):
        return "".join(c for i, c in enumerate("abc") if mask & (1 << i))
    for family, x, y, decisive in cases:
        common = 7
        for g in family:
            common &= g
        alone = sum(g for g in family if g.bit_count() == 1)
        out = possible(7, common, alone, min(g.bit_count() for g in family), (x, y, 0))
        limits = {k: list(out[k][0]["mistral-multi"]) for k in ("required", "sufficient")}
        assert limits[decisive] == [1, 1]
        assert [-1, 1] in limits.values()
        results[decisive] = dict(groups=[letters(g) for g in family], x=letters(x),
                                 y=letters(y), bounds=limits)
    return results


def audit():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    qrels, groups, runs = inputs()
    counts = Counter()
    curves = {m: {tag: [[0] * 7 for _ in range(100)] for _, _, tag in PAIRS} for m in NAMES}
    singles = {tag: [0] * 100 for _, _, tag in PAIRS}
    for q, pages in qrels.items():
        items = sorted(pages)
        ranks = [[r[q].get(p, 101) for p in items] for r in runs]
        n = len(pages)
        if n == 1:
            counts["one"] += 1
            for i, j, tag in PAIRS:
                a, b = ranks[i][0], ranks[j][0]
                for t in range(100):
                    singles[tag][t] += int(a <= t + 1) - int(b <= t + 1)
            continue
        counts["multi"] += 1
        counts["additional_bits_per_item_flag"] += n
        code = {p: 1 << i for i, p in enumerate(items)}
        rows = groups[q]
        required = sum(code[p] for p in pages if all(p in g for g in rows))
        sufficient = sum(code[p] for p in pages if {p} in rows)
        length = min(map(len, rows))
        actual = [min(max(r[q].get(p, 101) for p in g) for g in rows) for r in runs]
        for t in range(100):
            prefixes = tuple(sum(1 << i for i, pos in enumerate(rank) if pos <= t + 1)
                             for rank in ranks)
            truth = tuple(int(a <= t + 1) for a in actual)
            patterns = possible((1 << n) - 1, required, sufficient, length, prefixes)
            for name, (ranges, uncertain, states) in patterns.items():
                assert truth in states, (q, name, t)
                for i, j, tag in PAIRS:
                    lo, hi = ranges[tag]
                    dest = curves[name][tag][t]
                    dest[0] += lo
                    dest[1] += hi
                    dest[2] += truth[i] - truth[j]
                    dest[3] += int(lo != hi)
                    for z, val in enumerate(uncertain, 4):
                        dest[z] += val

    # Only now compare against the project's output files.
    ref = json.loads((COMP / "marker_results.json").read_bytes())
    sensitivity = json.loads((COMP / "sensitivity.json").read_bytes())["panels"]
    assert counts == ref["cohorts"] and counts["additional_bits_per_item_flag"] == 2118
    assert ref["fields"] == FIELDS and ref["cutoffs"] == [1, 3, 5, 10, 20, 50, 100]
    assert singles == ref["single_page_difference"]
    summary = {}
    for name, block in curves.items():
        summary[name] = {}
        for tag, rows in block.items():
            for t, row in enumerate(rows):
                assert row == ref["multi_page_rows"][name][tag][t], (name, tag, t + 1, row)
                if name in ("binary", "shortest"):
                    k = 1 if name == "binary" else 3
                    for group, offset in (("at_least_two_relevant", 0), ("all", singles[tag][t])):
                        check = sensitivity[group]["runs"][tag]["rows"][t]
                        assert [check[0], check[k], check[k+1]] == [row[i] + offset for i in (2, 0, 1)]
            stats = dict(multi_zero_in_bounds=sum(x[0] <= 0 <= x[1] for x in rows),
                         multi_ambiguous_sign=sum(x[0] < 0 < x[1] for x in rows),
                         all_zero_in_bounds=sum(x[0] <= -s <= x[1] for x, s in zip(rows, singles[tag])),
                         at10=dict(zip(FIELDS, rows[9])))
            assert stats == ref["summary"][name][tag]
            if name in ("required", "sufficient"):
                summary[name][tag] = dict(at10_low_actual_high=[rows[9][i] for i in (0, 2, 1)],
                                          zero_in_bounds=stats["multi_zero_in_bounds"],
                                          both_signs=stats["multi_ambiguous_sign"])
    total = counts["multi"] * len(PAIRS) * 100
    return dict(cohorts=counts, depth_range=[1, 100], pairs_per_scheme=total,
                strict_condition_checks=total * 2 * 2, matched_aggregate_rows=100*len(PAIRS)*len(NAMES),
                multi_page_markers={k: v for k, v in summary.items() if v},
                counterexamples=examples())


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    report = audit()
    path = HERE / "marker_checks.json"
    raw = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    if args.write:
        path.write_bytes(raw)
    if path.read_bytes() != raw:
        raise ValueError("Marker audit changed")
    print("PASS", report["cohorts"], report["strict_condition_checks"], "directional checks")
