"""Recheck two public development sets with the frozen FEVER certificate rules."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
import sys
import tarfile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
OLD = ROOT.parent / "evidence"
FROZEN = {
    "evidence_bounds.py": "02109f66f111595e531c78a1f703644937468ffc544e7be1c52d502307ee9ca6",
    "certificates.py": "6f13d231627de46862df1fa33c1d714a7ff7973c2a0f68b00190b3edf9f4bdd3",
}
if not __debug__:
    raise RuntimeError("Use a Python interpreter without -O")
sys.dont_write_bytecode = True
for filename, expected in FROZEN.items():
    assert sha256((OLD / filename).read_bytes()).hexdigest() == expected, filename
sys.path.insert(0, str(OLD))
from evidence_bounds import Roles, minimal
from certificates import find_swap, nested

SOURCES = {
    "scifact": {
        "url": "https://scifact.s3-us-west-2.amazonaws.com/release/latest/data.tar.gz",
        "archive_sha256": "11c621288d41ac144d29b13b0f8503b3820b7d6e8b1f6ff24dff335c196d76be",
        "member": "data/claims_dev.jsonl",
        "sha256": "86f0435d08fdb65d1aa41d1472684f57e6e71930626497bdf4d7a9ec1a632217",
    },
    "feverous": {
        "url": "https://fever.ai/download/feverous/feverous_dev_challenges.jsonl",
        "sha256": "1ac8cfd964d4dcedc5de3375850fe3f93d39b89a73a475734bde864da1701f8f",
    },
}


def read(name, offline, cache):
    spec = SOURCES[name]
    local = ROOT / ".cache" / (name + ".jsonl")
    if local.is_file():
        data = local.read_bytes()
    else:
        if offline:
            raise FileNotFoundError(local)
        with urlopen(spec["url"], timeout=60) as response:
            data = response.read(25_000_000)
        if "member" in spec:
            assert sha256(data).hexdigest() == spec["archive_sha256"]
            with tarfile.open(fileobj=BytesIO(data), mode="r:gz") as archive:
                data = archive.extractfile(spec["member"]).read(200_000)
    assert sha256(data).hexdigest() == spec["sha256"], name
    if cache and not local.exists():
        local.parent.mkdir(exist_ok=True)
        local.write_bytes(data)
    return [json.loads(row) for row in data.splitlines()]


def units(name, records):
    counts = Counter()
    result = []
    if name == "scifact":
        for r in records:
            if not r["evidence"]:
                counts["excluded_no_evidence_claims"] += 1
                continue
            counts["included_claims"] += 1
            counts["with_multiple_evidence_documents"] += int(len(r["evidence"]) > 1)
            for doc, groups in r["evidence"].items():
                labels = {g["label"] for g in groups}
                assert doc and len(labels) == 1 and labels <= {"SUPPORT", "CONTRADICT"}
                counts[next(iter(labels))] += 1
                result.append([g["sentences"] for g in groups])
    else:
        assert all(v == "" for v in records[0].values())
        counts["empty_metadata_lines_excluded"] = 1
        records = records[1:]
        for r in records:
            if r["label"] == "NOT ENOUGH INFO":
                counts["excluded_nei_claims"] += 1
                continue
            assert r["label"] in {"SUPPORTS", "REFUTES"}
            counts[r["label"]] += 1
            counts["included_claims"] += 1
            groups = [g["content"] for g in r["evidence"]]
            pages = set()
            for g in groups:
                for value in g:
                    mo = re.fullmatch(r"(.+?)_(sentence|cell|header_cell|table_caption|item)_(?:\d+_)*\d+", value)
                    assert mo
                    pages.add(mo.group(1))
            counts["with_multiple_evidence_documents"] += int(len(pages) > 1)
            result.append(groups)
    assert len({r["id"] for r in records}) == len(records)
    counts["claims"] = len(records)
    counts["nonempty_units"] = len(result)
    assert all(groups and all(groups) for groups in result)
    return result, counts


def mask(group):
    return sum(1 << x for x in group)


def exhaust(rows, n, k, roles, threshold, swap, stats):
    """Independent direct truth table over the untruncated gold rows."""
    if n > 12:
        stats["larger_units_not_enumerated"] += 1
        return
    stats["units_enumerated"] += 1
    original = [mask(g) for g in rows]
    truth = {}
    for a in range(1 << n):
        if a.bit_count() > k:
            continue
        expected = any(a & g == g for g in original)
        truth[a] = expected
        chosen = frozenset(i for i in range(n) if a & (1 << i))
        if roles is None:
            assert not expected
        else:
            assert roles.score(chosen) == expected
        if threshold is not None:
            total = sum(w for j, w in threshold.weights.items() if (1 << j) & a)
            assert (total >= threshold.cutoff) == expected
    stats["subsets_enumerated"] += len(truth)
    if threshold is not None:
        stats["positive_certificates_enumerated"] += 1
    if swap is not None:
        p, q, r, s = map(mask, (swap.left, swap.right, swap.new_left, swap.new_right))
        assert truth[p] and truth[q] and not truth[r] and not truth[s]
        assert all(((p >> i) & 1) + ((q >> i) & 1) ==
                   ((r >> i) & 1) + ((s >> i) & 1) for i in range(n))
        stats["negative_certificates_enumerated"] += 1


FIELDS = ("nonempty", "one_group", "multiple_groups", "multiple_minimal",
          "has_singleton", "fallback", "additive", "nonadditive", "undetermined",
          "additive_has_singleton", "nonadditive_has_singleton",
          "undetermined_has_singleton", "fallback_has_singleton")


def analyze(data, k):
    counters = defaultdict(lambda: Counter(dict.fromkeys(FIELDS, 0)))
    checks = Counter()
    unreachable = 0
    for raw in data:
        lookup = {v: i for i, v in enumerate(sorted({v for group in raw for v in group}))}
        rows = tuple(frozenset(lookup[v] for v in g) for g in raw)
        n = len(lookup)
        limit = min(n, k) if k else n
        active = frozenset(g for g in rows if len(g) <= limit)
        if not active:
            unreachable += 1
            exhaust(rows, n, limit, None, None, None, checks)
            continue
        mins = minimal(active)
        roles = Roles.encode(active)
        assert roles.decode() == mins
        threshold, swap = nested(mins), None
        if threshold is not None:
            assert threshold.verify(mins, n)
            label = "additive"
        else:
            swap = find_swap(rows, mins)
            if swap is None:
                label = "undetermined"
            else:
                assert swap.verify(rows, limit)
                label = "nonadditive"
        exhaust(rows, n, limit, roles, threshold, swap, checks)
        multi = len(active) > 1
        singleton = any(len(g) == 1 for g in active)
        update = dict(nonempty=1, one_group=int(not multi), multiple_groups=int(multi),
                      multiple_minimal=int(len(mins) > 1), has_singleton=int(singleton),
                      fallback=int(bool(roles.fallback)),
                      fallback_has_singleton=int(singleton and bool(roles.fallback)))
        update[label] = 1
        update[label + "_has_singleton"] = int(singleton)
        for cohort in ("reachable", "multi" if multi else "one"):
            counters[cohort].update(update)
    for c in counters.values():
        assert c["nonempty"] == c["one_group"] + c["multiple_groups"]
        assert c["nonempty"] == c["additive"] + c["nonadditive"] + c["undetermined"]
        assert c["has_singleton"] == sum(c[s + "_has_singleton"] for s in
                                         ("additive", "nonadditive", "undetermined"))
    assert counters["reachable"]["nonempty"] + unreachable == len(data)
    return {"always_false": unreachable, "cohorts": dict(counters), "independent": checks}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--offline", action="store_true")
    parser.add_argument("--cache", action="store_true")
    args = parser.parse_args()
    report = {"public_sources": SOURCES, "frozen": FROZEN,
              "protocol_sha256": sha256((ROOT / "PROTOCOL.md").read_bytes()).hexdigest()}
    for key in SOURCES:
        data, counts = units(key, read(key, **vars(args)))
        print(key, dict(counts))
        info = report[key] = {"units": counts}
        for name, budget in [("five", 5), ("unlimited", None)]:
            out = info[name] = analyze(data, budget)
            print(name, out["always_false"], dict(out["cohorts"]["reachable"]))
            print("multi", dict(out["cohorts"]["multi"]), dict(out["independent"]))
    (ROOT / "summary.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n",
                                      encoding="utf-8")


if __name__ == "__main__":
    main()
