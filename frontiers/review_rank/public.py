"""Reconstruct every comparison aggregate from local inputs, without project imports."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from math import log
from pathlib import Path
import re

import numpy as np
from scipy.optimize import milp, LinearConstraint

HERE = Path(__file__).resolve().parent
EV = HERE.parent / "evidence" / ".cache"
RANKS = HERE.parent / "comparison" / ".cache"
MODELS = ("mistral", "multi", "bm25")
CUTOFFS = (1, 3, 5, 10, 20, 50, 100)
PAIRS = tuple(combinations(range(3), 2))
SOURCES = {
    EV / "test.tsv": "6599dab4e2189ca5eb5216546021710c06dc8bdd1a0c59cc1fa52129c6e038b3",
    EV / "bm25.json": "99e47dddd4bff9ee5933c6e01c0cb1989750d13498d89b4c2eb943a3f7fd2c9c",
    EV / "dev.jsonl": "e89865bfe1b4dd054e03dd57d7241a6fde24862905f31117cf0cd719f7c78df7",
    RANKS / "mistral.json": "84a5aea46e6490c093f5ed26c562cf8557a1071ca663316008bcf8d804a3d7d9",
    RANKS / "multi.json": "4a171eefee921ba7c373aa23462554f44ebf23b05c6e74e77fbad186712c593d",
}


def page(name):
    replacements = {"-COLON-": ":", "-LRB-": "(", "-RRB-": ")", "-LSB-": "[", "-RSB-": "]"}
    return re.sub(r"-(?:COLON|[LR][RS]B)-", lambda m: replacements[m.group()], name)


def load():
    for path, digest in SOURCES.items():
        assert sha256(path.read_bytes()).hexdigest() == digest, path
    test = defaultdict(set)
    lines = (EV / "test.tsv").read_text(encoding="utf8").splitlines()
    assert lines[0] == "query-id\tcorpus-id\tscore"
    for line in lines[1:]:
        q, p, v = line.split("\t")
        assert p not in test[q] and v == "1"
        test[q].add(p)
    data = (json.loads(line) for line in (EV / "dev.jsonl").read_bytes().splitlines())
    records = {}
    for row in data:
        q = str(row["id"])
        if q in test:
            assert q not in records
            records[q] = row
    groups = {q: [{page(entry[2]) for entry in row} for row in obj["evidence"]]
              for q, obj in records.items()}
    assert all(set.union(*g) == test[q] and min(map(len, g)) > 0 for q, g in groups.items())
    bm = json.loads((EV / "bm25.json").read_bytes())
    assert set(test) == bm["pool"].keys() == set(bm["qids"]) == records.keys()
    assert len(bm["qids"]) == len(test) == 6666
    runs = []
    for m in MODELS[:2]:
        obj = json.loads((RANKS / (m + ".json")).read_bytes())
        assert obj["qrels_sha256"] == SOURCES[EV / "test.tsv"]
        assert obj["min_depth"] == obj["max_depth"] == 1000 and obj["num_rows"] == 6666000
        assert set(obj["hits"]) == set(test)
        for q, hits in obj["hits"].items():
            assert hits.keys() <= test[q] and len(set(hits.values())) == len(hits)
            assert all(1 <= k <= 100 for k in hits.values())
        runs.append(obj["hits"])
    pool = {}
    for q, candidates in bm["pool"].items():
        assert len({p for p, v in candidates}) == len(candidates) == 100
        assert all(z[1] >= t[1] for z, t in zip(candidates, candidates[1:]))
        pool[q] = {p: k for k, (p, v) in enumerate(candidates, 1)}
    runs.append(pool)
    counts = Counter(obj["label"] for obj in records.values())
    counts["multi_page"] = sum(len(u) > 1 for u in test.values())
    counts["multiple_lines"] = sum(len(g) > 1 for g in groups.values())
    return test, groups, runs, counts


def margin_pairs(groups, pages, depths, i, j, actual, diagnostics):
    """Enumerate EXACT possible completion times. Do not traverse a frontier."""
    degree = Counter(p for row in groups for p in row)
    sizes = Counter(map(len, groups))
    n = len(pages)
    if n == 1 or len(groups) == 1 or (len(sizes) == 1 and (1 in sizes or n in sizes)):
        return {actual}
    # Variables count copies of each candidate row. Mandatory items are in every row.
    mandatory = {p for p in pages if degree[p] == len(groups)}
    allowed = [r for r in depths if len(r) in sizes and mandatory.issubset(r)]
    coords = [(depths[r][i], depths[r][j]) for r in allowed]
    possible = {actual}
    if len(set(coords)) == 1:
        return possible
    matrix = np.array([[int(p in r) for r in allowed] for p in pages] +
                      [[int(len(r) == s) for r in allowed] for s in sizes], dtype=float)
    rhs = np.array([degree[p] for p in pages] + list(sizes.values()), dtype=float)
    for x, y in product(sorted({a for a, b in coords}), sorted({b for a, b in coords})):
        if (x, y) == actual:
            continue
        # No row may complete earlier. At least one must complete exactly at
        # x and at least one at y, possibly two distinct rows.
        sel = [k for k, (a, b) in enumerate(coords) if a >= x and b >= y]
        exact = np.array([[int(coords[k][d] == v) for k in sel]
                          for d, v in enumerate((x, y))], dtype=float)
        mat = matrix[:, sel]
        if not sel or min(exact.sum(axis=1)) == 0 or min(mat.sum(axis=1)) == 0:
            continue
        diagnostics["milp_calls"] += 1
        result = milp(c=np.zeros(len(sel)), integrality=1,
                      constraints=[LinearConstraint(mat, rhs, rhs),
                                   LinearConstraint(exact, 1, np.inf)])
        if result.success:
            z = np.rint(result.x)
            assert (z >= 0).all() and (mat @ z == rhs).all() and (exact @ z >= 1).all()
            diagnostics["verified_feasible"] += 1
            possible.add((x, y))
        else:
            assert result.status == 2, result
            diagnostics["solver_infeasible"] += 1
    return possible


def combine(left, right):
    return {(min(a, b), min(c, d)) for a, c in left for b, d in right}


def utility(t):
    return Fraction(1, t) if t <= 100 else Fraction()


def update(obj, name, values):
    lo, hi = min(values), max(values)
    obj.update({name + "_low": lo, name + "_high": hi,
                name + "_variable": int(lo < hi), name + "_admits_both_signs": int(lo < 0 < hi)})
    return lo, hi


def audit():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    test, groups, runs, composition = load()
    single = {str(k): {m: Counter() for m in MODELS} for k in CUTOFFS}
    pairs = {str(k): defaultdict(Counter) for k in CUTOFFS}
    joint = defaultdict(Counter)
    reciprocal = Counter()
    examples = {}
    diagnostics = Counter(query_page_pairs=sum(map(len, test.values())), queries=len(test))
    for q in sorted(test, key=int):
        pages = sorted(test[q])
        n = len(pages)
        maps = [run[q] for run in runs]
        rows = [r for s in range(1, n + 1) for r in combinations(pages, s)]
        depths = {r: tuple(max(m.get(p, 101) for p in r) for m in maps) for r in rows}
        orig = [min(depths[tuple(sorted(r))][i] for r in groups[q]) for i in range(3)]
        shortest = min(map(len, groups[q]))
        for i, m in enumerate(MODELS):
            reciprocal[m] += utility(orig[i])
            for k in CUTOFFS:
                top = {p: t for p, t in maps[i].items() if t <= k and p in test[q]}
                complete = any(row <= top.keys() for row in groups[q])
                assert complete == (orig[i] <= k)
                dcg = sum(log(2) / log(1 + t) for t in top.values())
                ideal = sum(log(2) / log(1 + t) for t in range(1, min(n, k) + 1))
                single[str(k)][m].update({"any": int(bool(top)), "all": int(len(top) == n),
                                          "complete": int(complete), "ndcg": dcg / ideal,
                                          "recall": Fraction(len(top), n)})
        for i, j in PAIRS:
            tag = MODELS[i] + "-" + MODELS[j]
            actual = orig[i], orig[j]
            observed = utility(actual[0]) - utility(actual[1])
            joint[tag]["observed"] += observed
            for k in CUTOFFS:
                d = int(actual[0] <= k) - int(actual[1] <= k)
                pairs[str(k)][tag].update({"complete_difference": d,
                                           "left_only": int(d == 1), "right_only": int(d == -1)})
            # Two first-completing rows and the full universe suffice to
            # reproduce any pair. If required, retain a shortest row as well.
            x = {(d[i], d[j]) for d in depths.values()}
            y = {(d[i], d[j]) for r, d in depths.items() if len(r) >= shortest}
            z = {(d[i], d[j]) for r, d in depths.items() if len(r) == shortest}
            possibilities = {
                "binary": combine(x, x),
                "shortest": combine(combine(y, y), z),
                "margins": margin_pairs(groups[q], pages, depths, i, j, actual, diagnostics),
            }
            for name, options in possibilities.items():
                assert actual in options, (q, actual, options)
                for k in CUTOFFS:
                    update(pairs[str(k)][tag], name, [int(a <= k) - int(b <= k) for a, b in options])
                lo, hi = update(joint[tag], name, [utility(a) - utility(b) for a, b in options])
                l0, h0 = lo, hi
                if len(options) > 1:
                    l0 = h0 = Fraction()
                    for k in range(1, 101):
                        vals = [int(a <= k) - int(b <= k) for a, b in options]
                        l0 += min(vals) * (utility(k) - utility(k + 1))
                        h0 += max(vals) * (utility(k) - utility(k + 1))
                strict = l0 < lo or hi < h0
                joint[tag].update({name + "_separate_cutoffs_low": l0,
                                   name + "_separate_cutoffs_high": h0, name + "_strict": int(strict)})
                if strict and name not in examples:
                    examples[name] = dict(qid=q, systems=tag, actual=str(observed),
                                          a=[maps[i].get(p, 101) for p in pages],
                                          b=[maps[j].get(p, 101) for p in pages],
                                          common=[str(lo), str(hi)], separate=[str(l0), str(h0)])
    total = len(test)
    for cutoffs in single.values():
        for row in cutoffs.values():
            for field in ("ndcg", "recall"):
                row[field] = round(float(row[field] / total), 9)
    for obj in [reciprocal, *joint.values()]:
        for field, val in obj.items():
            if isinstance(val, Fraction):
                obj[field] = round(float(val / total), 10)
    reconstruction = dict(n=total, composition=composition, count_metrics=single,
                          difference_counts=pairs, reciprocal_means=reciprocal,
                          paired_reciprocal_means_and_counts=joint, examples_of_looseness=examples)
    return reconstruction, diagnostics


def compare_tree(actual, expected, prefix=""):
    if isinstance(expected, dict):
        assert actual.keys() == expected.keys(), prefix
        return sum(compare_tree(actual[k], v, prefix + "/" + k) for k, v in expected.items())
    if isinstance(expected, list):
        assert len(actual) == len(expected), prefix
        return sum(compare_tree(a, b, prefix + "/" + str(i))
                   for i, (a, b) in enumerate(zip(actual, expected)))
    assert actual == expected, (prefix, actual, expected)
    return 1


def run():
    actual, diagnostics = audit()
    raw = (HERE.parent / "comparison" / "results.json").read_bytes()
    expected = json.loads(raw)
    assert actual.keys() == expected.keys()
    # Each named block has a leaf count and canonical digest. No rankings are copied.
    blocks = {}
    for section, obj in actual.items():
        if section in ("count_metrics", "difference_counts"):
            leaves = [(str(k) + "/" + m, values[m], expected[section][k][m])
                      for k, values in obj.items() for m in values]
        elif section == "paired_reciprocal_means_and_counts":
            leaves = [(tag, values, expected[section][tag]) for tag, values in obj.items()]
        else:
            leaves = [("", obj, expected[section])]
        compare_tree(obj, expected[section], section)
        for suffix, actual_row, expected_row in leaves:
            label = (section + "/" + suffix).rstrip("/")
            count = compare_tree(actual_row, expected_row, label)
            canonical = json.dumps(actual_row, sort_keys=True, separators=(",", ":")).encode()
            blocks[label] = {"matched_fields": count, "sha256": sha256(canonical).hexdigest()}
    return dict(matched_fields=sum(b["matched_fields"] for b in blocks.values()),
                diagnostics=diagnostics, matched_blocks=blocks,
                expected_file_sha256=sha256(raw).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    path = HERE / "checks.json"
    report = run()
    raw = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    if args.write:
        path.write_bytes(raw)
    if path.read_bytes() != raw:
        raise ValueError("Public-data audit changed")
    print("PASS", report["matched_fields"], "fields", report["diagnostics"])
