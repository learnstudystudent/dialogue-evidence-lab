"""Offline cross-corpus check. No rankings and no limit on evidence group size."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path[:0] = [str(HERE.parent / d) for d in ("transfer", "comparison")]
from recheck import SOURCES, read, units
from markers import Marker

# Before minimization: n>=2, unrestricted X, and one marker type at a time.
KINDS = ("required", "sufficient")
ID = re.compile(r"(?:sentence|table_caption)_[0-9]+|item_[0-9]+_[0-9]+|"
                r"(?:header_cell|cell)_[0-9]+_[0-9]+_[0-9]+")


def project(name):
    rows = read(name, offline=True, cache=False)
    raw, counts = units(name, rows)
    if name == "scifact":
        assert all(type(x) is int and x >= 0 for f in raw for g in f for x in g)
        return raw, counts
    claims = [r for r in rows[1:] if r["label"] in ("SUPPORTS", "REFUTES")]
    projected = []
    for claim, original in zip(claims, raw, strict=True):
        family = []
        for g, ids in zip(claim["evidence"], original, strict=True):
            assert ids == g["content"]
            group = set()
            for item in ids:
                # The cached titles have no underscores. Refuse any mismatch,
                # including a header_cell parsed as cell on a different page.
                page, _, suffix = item.partition("_")
                titles = {v for v in g["context"][item] if v.endswith("_title")}
                assert titles == {page + "_title"} and page and ID.fullmatch(suffix)
                group.add(page)
                counts["verified_item_occurrences"] += 1
            family.append(group)
        projected.append(family)
    assert sum(len(set.union(*f)) >= 2 for f in projected) == counts["with_multiple_evidence_documents"]
    return projected, counts


def exhaustive():
    # Across ALL original families of n<=4, pool complete truth tables by
    # their marker bits. Bit x records whether subset x contains a full group.
    families = subsets = classes = 0
    for n in range(2, 5):
        u = (1 << n) - 1
        tables = {}
        for selection in range(1, 1 << u):
            groups = [g for g in range(1, u + 1) if selection >> (g-1) & 1]
            union, m, p = 0, u, 0
            for g in groups:
                union |= g
                m &= g
                if g.bit_count() == 1:
                    p |= g
            if union != u:
                continue
            families += 1
            truth = sum(1 << x for x in range(u + 1) if any(g & x == g for g in groups))
            for key in (("required", m), ("sufficient", p)):
                tables.setdefault(key, set()).add(truth)
        for (kind, bits), options in tables.items():
            decode = lambda x: frozenset(i for i in range(n) if x >> i & 1)
            marker = Marker(decode(u), decode(bits), kind)
            assert (len(options) == 1) == (n == 2 or bits.bit_count() >= n - 1)
            classes += 1
            for x in range(u + 1):
                possible = {(t >> x) & 1 for t in options}
                assert marker.single(decode(x)) == (min(possible), max(possible))
                subsets += 1
    return dict(families=families, marker_classes=classes, marker_queries=subsets)


def analyze(name):
    data, source = project(name)
    fields = ("units", "M_exact", "P_exact", "both", "neither", "union_shrinks", "items_lost")
    strata = {key: Counter(dict.fromkeys(fields, 0)) for key in ("all", "n2", "n3plus")}
    queries = checked = largest = 0
    for f in data:
        groups = {frozenset(g) for g in f}
        u = frozenset.union(*groups)
        n = len(u)
        if n < 2:
            continue
        largest = max(largest, n)
        mins = [g for g in groups if not any(h < g for h in groups)]
        lost = len(u - frozenset.union(*mins))
        flags = [frozenset.intersection(*groups), frozenset(x for g in groups if len(g) == 1 for x in g)]
        m, p = [n == 2 or len(b) >= n - 1 for b in flags]
        for key in ("all", "n2" if n == 2 else "n3plus"):
            strata[key].update(units=1, M_exact=int(m), P_exact=int(p),
                               both=int(m and p), neither=int(not (m or p)),
                               union_shrinks=int(lost > 0), items_lost=lost)
        if n <= 12:
            checked += 1
            items = sorted(u)
            markers = [Marker(u, bits, kind) for bits, kind in zip(flags, KINDS)]
            unique = [True, True]
            for x in range(1 << n):
                chosen = {v for i, v in enumerate(items) if x >> i & 1}
                hit = any(all(v in chosen for v in g) for g in f)
                assert hit == any(g <= chosen for g in mins)
                for i, marker in enumerate(markers):
                    lo, hi = marker.single(chosen)
                    assert lo <= hit <= hi
                    unique[i] &= lo == hi
                queries += 1
            assert unique == [m, p]
    assert strata["all"] == strata["n2"] + strata["n3plus"]
    return dict(source_sha256=SOURCES[name]["sha256"], source_counts=source,
                strata=strata, excluded_singleton_universe=len(data)-strata["all"]["units"],
                max_n=largest, units_exhausted=checked, subsets_exhausted=queries)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true", help="regenerate the summary")
    args = cli.parse_args()
    out = {"all_families_n2_to_4": exhaustive(), "feverous_pages": analyze("feverous"),
           "scifact_sentences": analyze("scifact")}
    data = (json.dumps(out, sort_keys=True, indent=2) + "\n").encode()
    dest = HERE / "summary.json"
    if args.write:
        dest.write_bytes(data)
    assert data == dest.read_bytes(), "different summary"
    print("PASS", {k: v["strata"]["all"]["units"] for k, v in out.items() if "strata" in v})


if __name__ == "__main__":
    main()
