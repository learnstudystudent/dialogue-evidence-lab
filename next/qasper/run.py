"""Offline QASPER dev evaluation. See PROTOCOL.md. Uses the standard library."""
from __future__ import annotations

from collections import Counter, defaultdict
import argparse
import csv
from hashlib import sha256
import io
from itertools import combinations
import json
import math
from pathlib import Path
import random
import re
import tarfile
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent
ARCHIVE = "qasper-train-dev-v0.3.tgz"
URL = "https://qasper-dataset.s3.us-west-2.amazonaws.com/" + ARCHIVE
DEV = "qasper-dev-v0.3.json"
ARCHIVE_SHA = "a28fdf966db827bcee3d873107d6b6669864fb7ca8fbf73a192f5e39191bdb5a"
DEV_SHA = "2ae7ee62a65b1c4225791c70de80c2aad4e8998cf1fd4f09a53103db4f21af93"
PLAN_SHA = "460d03167c01cb73bb080829fccc60d825ca78404fa1cd7cc1b87d71b6c0e50f"
OFFSETS = {"B": (0,), "F": (0, 1, 2), "W": (0, -1, 1), "L": (0, -1, -2)}
REASONS = ("no_annotation", "unanswerable", "answer_invalid", "no_evidence", "blank_item",
           "figure_table", "non_body", "ambiguous_body", "whitespace_only", "missing",
           "answer_disagreement")
ALL_UNITS = ("strict", "strict_multi", "mixed", "legal_signature")
KS = (10, 5)
TOKENS = re.compile("[a-z0-9]+")


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def verify_plan():
    # Permit Windows checkout newline conversion without changing the logical file.
    raw = (HERE / "PROTOCOL.md").read_bytes().replace(b"\r\n", b"\n")
    require(sha256(raw).hexdigest() == PLAN_SHA, "protocol SHA-256 mismatch")


def load_dev(download=False):
    verify_plan()
    path = HERE / ".cache" / ARCHIVE
    if not path.is_file():
        if not download:
            raise FileNotFoundError("local cache missing; run with --download to fetch official v0.3")
        with urlopen(URL, timeout=120) as stream:
            raw = stream.read(12_000_000)
        require(sha256(raw).hexdigest() == ARCHIVE_SHA, "official source SHA-256 mismatch")
        path.parent.mkdir(exist_ok=True)
        with path.open("xb") as out:
            out.write(raw)
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == ARCHIVE_SHA, "archive SHA-256 mismatch")
    # Avoid unpacking paths, or deserializing any training data.
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tf:
        member = tf.getmember(DEV)
        require(member.isfile(), "wrong dev archive entry")
        dev = tf.extractfile(member).read()
    require(sha256(dev).hexdigest() == DEV_SHA, "dev SHA-256 mismatch")
    data = json.loads(dev)
    require(len(data) == 281 and sum(len(d["qas"]) for d in data.values()) == 1005,
            "unexpected split")
    return data


def collapse(text):
    return " ".join(text.split())


def signature(a):
    """Match by type and constrained normalization only. False is a valid answer."""
    def norm(s):
        return collapse(s.casefold())
    if a["unanswerable"]:
        return None
    choices = []
    if isinstance(a["yes_no"], bool):
        choices.append(("boolean", a["yes_no"]))
    if a["extractive_spans"]:
        parts = tuple(map(norm, a["extractive_spans"]))
        if not all(parts):
            return None
        choices.append(("extractive", parts))
    if norm(a["free_form_answer"]):
        choices.append(("free", norm(a["free_form_answer"])))
    return choices[0] if len(choices) == 1 else None


def windows(anchors, sections, within_section=False, k=10):
    """Expand ranked anchors in a fixed order and deduplicate by physical position."""
    out = {}
    n = len(sections)
    for method, offsets in OFFSETS.items():
        items = []
        for a in anchors:
            for shift in offsets:
                j = a + shift
                if 0 <= j < n and (not within_section or sections[a] == sections[j]) and j not in items:
                    items.append(j)
                    if len(items) == k:
                        break
            if len(items) == k:
                break
        require(len(items) == len(set(items)) == min(k, n), "budget")
        require(not n or items[0] == anchors[0], "first anchor")
        out[method] = tuple(items)
    return out


class Paper:
    """Build the candidate index exclusively from body text. Keep location checks separate."""
    def __init__(self, p):
        self.positions = defaultdict(list)
        self.sections = []
        self.flags = Counter()
        self.frequency = []
        self.lengths = []
        df = Counter()
        for s, section in enumerate(p["full_text"]):
            for text in section["paragraphs"]:
                self.flags["raw_paragraphs"] += 1
                if not text.strip():
                    self.flags["empty_paragraphs"] += 1
                    continue
                self.positions[text].append(len(self.sections))
                self.sections.append(s)
                f = Counter(TOKENS.findall(text.lower()))
                self.frequency.append(f)
                self.lengths.append(sum(f.values()))
                df.update(f.keys())
        self.lengths = tuple(self.lengths)
        n = len(self.lengths)
        self.flags["body_paragraphs"] += n
        self.flags["repeated_text_classes"] += sum(len(v) > 1 for v in self.positions.values())
        self.flags["positions_with_repeated_text"] += sum(len(v) for v in self.positions.values() if len(v) > 1)
        self.flags["papers_under_10"] += int(n < 10)
        self.flags["papers_under_5"] += int(n < 5)
        self.idf = {term: math.log(1 + (n - count + .5) / (count + .5)) for term, count in df.items()}
        avg = sum(self.lengths) / n if n else 0
        self.norms = [1.2 * (.25 + .75 * length / (avg or 1)) for length in self.lengths]
        # Location QA. None of these fields influence scores, anchors, or windows.
        self.captions = {f["caption"] for f in p["figures_and_tables"]}
        self.extra = {p["title"], p["abstract"], *(s["section_name"] for s in p["full_text"])}
        self.whitespace = {collapse(t) for t in self.positions}

    def rank(self, question):
        terms = sorted(set(TOKENS.findall(question.lower())) & self.idf.keys())
        def score(i):
            f, b = self.frequency[i], self.norms[i]
            return sum(self.idf[t] * f[t] * 2.2 / (f[t] + b) for t in terms if t in f)
        return tuple(sorted(range(len(self.sections)), key=lambda i: (-round(score(i), 10), i)))

    def locate(self, text):
        if not text.strip():
            return "blank_item", None
        if text.startswith("FLOAT SELECTED") or text in self.captions:
            return "figure_table", None
        if text in self.extra:
            return "non_body", None
        pos = self.positions.get(text, ())
        if len(pos) > 1:
            return "ambiguous_body", None
        if len(pos) == 1:
            return "unique_body", pos[0]
        if collapse(text) in self.whitespace:
            return "whitespace_only", None
        return "missing", None


def account(label, reasons, stats):
    require(set(reasons) <= set(REASONS), "unknown exclusion reason")
    first = next((r for r in REASONS if r in reasons), "eligible")
    stats[label + "_first"][first] += 1
    stats[label + "_overlap"].update(reasons)


def assess(paper, annotation, stats):
    a = annotation["answer"]
    sig = signature(a)
    bad = set()
    if a["unanswerable"]:
        bad.add("unanswerable")
    elif sig is None:
        bad.add("answer_invalid")
    if not a["evidence"]:
        bad.add("no_evidence")
    positions = []
    for t in a["evidence"]:
        reason, j = paper.locate(t)
        stats["evidence_status"][reason] += 1
        if j is None:
            bad.add(reason)
        else:
            positions.append(j)
    copies = len(positions) - len(set(positions))
    stats["duplicates"]["repeated_positions_in_annotations"] += copies
    stats["duplicates"]["annotations_with_repeated_positions"] += int(copies > 0)
    stats["total"]["items"] += len(a["evidence"])
    stats["total"]["annotations"] += 1
    account("annotations", bad, stats)
    return sig, bad, tuple(sorted(set(positions))), annotation["worker_id"]


def iter_units(dev, stats, include_diagnostic=True):
    """Emit one anonymous-by-text record per unit; raw material never leaves memory."""
    qids, aids = set(), set()
    for pid, p in sorted(dev.items()):
        paper = Paper(p)
        stats["body"].update(paper.flags)
        stats["total"]["papers"] += 1
        for qi, q in enumerate(p["qas"]):
            stats["total"]["questions"] += 1
            stats["duplicates"]["question_ids"] += int(q["question_id"] in qids)
            qids.add(q["question_id"])
            for a in q["answers"]:
                stats["duplicates"]["annotation_ids"] += int(a["annotation_id"] in aids)
                aids.add(a["annotation_id"])
            # All questions are ranked before reading the corresponding evidence.
            anchors = paper.rank(q["question"])
            ranks = windows(anchors, paper.sections)
            restricted = windows(anchors, paper.sections, within_section=True)
            anns = [assess(paper, a, stats) for a in q["answers"]]
            issues = set().union(*(a[1] for a in anns)) if anns else {"no_annotation"}
            signatures = {a[0] for a in anns if a[0] is not None}
            if len(signatures) > 1:
                issues.add("answer_disagreement")
            account("questions", issues, stats)
            stats["annotations_per_question"][str(len(anns))] += 1
            stats["duplicates"]["questions_with_repeated_workers"] += int(len({a[3] for a in anns}) < len(anns))
            def make(cohort, rows):
                return dict(cohort=cohort, paper_id=pid, question_id=q["question_id"],
                            index=qi, groups=tuple(a[2] for a in rows),
                            workers=len({a[3] for a in rows if a[3]}),
                            lengths=paper.lengths, rankings=ranks,
                            within_section=restricted, answer_types=tuple(a[0][0] for a in rows))
            if not issues:
                row = make("strict", anns)
                yield row
                if include_diagnostic and row["workers"] >= 2:
                    yield dict(row, cohort="strict_multi")
            elif issues == {"answer_disagreement"}:
                yield make("mixed", anns)
            if include_diagnostic:
                by_signature = defaultdict(list)
                for a in anns:
                    if not a[1]:
                        by_signature[a[0]].append(a)
                for rows in by_signature.values():
                    yield make("legal_signature", rows)


def iter_cases():
    """Local API. Yield strict and mixed questions only, without texts or worker IDs."""
    for row in iter_units(load_dev(), defaultdict(Counter), include_diagnostic=False):
        yield {k: row[k] for k in ("cohort", "paper_id", "question_id", "groups",
                                   "lengths", "rankings", "workers")}


MARKS = ("U", "C", "M", "P")
OBJECTIVES = ("G", "ALL", "ANY")


def mask(items):
    out = 0
    for i in items:
        out |= 1 << i
    return out


def encode(groups):
    """Use physical positions for bit indices. U is always retained. Never compress it."""
    family = set(groups)
    require(family and all(g > 0 for g in family), "empty group")
    u, m, p = 0, next(iter(family)), 0
    for group in family:
        u |= group
        m &= group
        if group.bit_count() == 1:
            p |= group
    minima = tuple(g for g in family if not any(h != g and h & g == h for h in family))
    c = minima[0] if len(minima) == 1 else 0
    return {"U": u, "C": c, "M": m, "P": p}


def for_all(u, key, value):
    n = u.bit_count()
    if key == "U":
        return n == 1
    if key == "C":
        return n <= 2 or bool(value)
    return n <= 2 or value.bit_count() >= n - 1


def at_prefix(u, key, value, x):
    """Min and max hit over all cover families compatible with one mark."""
    if key == "C":
        if value:
            hit = int(x & value == value)
            return hit, hit
        if u.bit_count() == 2:
            return int(bool(x)), int(bool(x))
    if key == "P":
        singleton = bool(x & value)
        return int(singleton or x == u), int(singleton or x.bit_count() >= 2)
    if key == "M":
        all_required = x & value == value
        return (int(all_required and (u ^ x).bit_count() <= 1),
                int(all_required and bool(x)))
    return int(x == u), int(bool(x))


def pair_bounds(u, key, value, x, y):
    """Difference under one common latent family. x,y must already be restricted to U."""
    a, b = at_prefix(u, key, value, x)
    c, d = at_prefix(u, key, value, y)
    def upper(i, j, can_hit, must_hit):
        possible = can_hit and not must_hit and (i & ~j)
        if possible and key == "C" and not value and u.bit_count() > 2:
            possible = (u ^ j).bit_count() >= 2 or i.bit_count() >= 2
        if possible:
            return 1
        return -int(not can_hit and must_hit)
    return -upper(y, x, d, a), upper(x, y, b, c)


def classify(row):
    groups = set(map(mask, row["groups"]))
    codes = encode(groups)
    u = codes["U"]
    only_union = encode({u})
    n = u.bit_count()
    counts = Counter(units=1, annotations=len(row["groups"]), several_workers=int(row["workers"] >= 2),
                     distinct_groups=len(groups), alternative_sets=int(len(groups) > 1))
    for name, ans in (("observed", codes), ("one_union_group", only_union)):
        for key in MARKS:
            counts[name + "_" + key + "_exact"] += int(for_all(u, key, ans[key]))
        counts[name + "_C_zero"] += int(not ans["C"])
    counts["same_group_more_than_once"] += int(len(groups) < len(row["groups"]))
    for a, b in combinations(map(mask, row["groups"]), 2):
        if a == b:
            kind = "same"
        elif a & b in (a, b):
            kind = "nested"
        elif not (a & b):
            kind = "disjoint"
        else:
            kind = "overlap"
        counts["pairs_" + kind] += 1
    require(sum(counts["pairs_" + t] for t in ("same", "nested", "disjoint", "overlap"))
            == math.comb(len(row["groups"]), 2), "annotation pairs")
    return groups, codes, counts


def retrieval(row, groups, codes, k, within=False):
    u = codes["U"]
    methods = row["within_section"] if within else row["rankings"]
    size = min(k, len(row["lengths"]))
    subsets = {}
    labels = {}
    totals = Counter(units=1, returned=size, under_k=int(size < k),
                     G_unreachable=int(min(g.bit_count() for g in groups) > size),
                     ALL_unreachable=int(u.bit_count() > size))
    for method in OFFSETS:
        items = methods[method][:k]
        require(len(items) == len(set(items)) == size, "list length")
        x = mask(items) & u
        subsets[method] = x
        labels[method] = {"G": int(any(g & x == g for g in groups)),
                          "ALL": int(x == u), "ANY": int(x != 0)}
        all_, g, any_ = (labels[method][obj] for obj in ("ALL", "G", "ANY"))
        require(all_ <= g <= any_, "non-monotone hit")
        totals[method + "_tokens"] += sum(row["lengths"][i] for i in items)
        for obj in OBJECTIVES:
            totals[method + "_" + obj] += labels[method][obj]
        for key in MARKS:
            low, high = at_prefix(u, key, codes[key], x)
            require(low <= g <= high, "prefix bound failure")
            require(not for_all(u, key, codes[key]) or low == high, "exact mark failure")
            totals[method + "_" + key + "_resolved"] += int(low == high)
    pair = Counter()
    for obj in OBJECTIVES:
        delta = labels["F"][obj] - labels["W"][obj]
        pair[obj + "_net"] += delta
        pair[obj + "_wins"] += int(delta > 0)
        pair[obj + "_losses"] += int(delta < 0)
    for key in MARKS:
        low, high = pair_bounds(u, key, codes[key], subsets["F"], subsets["W"])
        require(low <= pair["G_net"] <= high, "pair bound failure")
        pair[key + "_low"] += low
        pair[key + "_high"] += high
        pair[key + "_unresolved"] += int(low != high)
    return totals, pair


def quantile(values, p):
    index = p * (len(values) - 1)
    lo = math.floor(index)
    hi = math.ceil(index)
    return values[lo] + (index - lo) * (values[hi] - values[lo])


def bootstrap(papers):
    by_paper = [(sum(papers[pid]), len(papers[pid])) for pid in sorted(papers)]
    rng = random.Random(20261216)
    def pct(pairs):
        net, total = zip(*pairs)
        return 100 * sum(net) / sum(total)
    values = sorted(pct(rng.choices(by_paper, k=len(by_paper))) for _ in range(10_000))
    return {"n_papers": len(papers), "n_questions": sum(pair[1] for pair in by_paper),
            "n_draws": len(values), "seed": 20261216, "F_minus_W_pp": round(pct(by_paper), 6),
            "percentile_95_pp": [round(quantile(values, p), 6) for p in (.025, .975)]}


def group_keys(n):
    yield "all"
    yield "n=" + str(n)
    if n >= 2:
        yield "n>=2"
    if n >= 3:
        yield "n>=3"


def ranked_subset(units, name):
    summary = defaultdict(Counter)
    retrievals = {}
    paper_counts = defaultdict(list)
    questions = defaultdict(set)
    papers = defaultdict(set)
    types = Counter()
    for row in units:
        groups, codes, counts = classify(row)
        n = codes["U"].bit_count()
        strata = list(group_keys(n))
        types["+".join(sorted(set(row["answer_types"])))] += 1
        for key in strata:
            summary[key].update(counts)
            questions[key].add((row["paper_id"], row["index"]))
            papers[key].add(row["paper_id"])
        for within in ([False, True] if name == "strict" else [False]):
            for k in KS:
                totals, pair = retrieval(row, groups, codes, k, within)
                tag = ("section" if within else "paper") + "_k" + str(k)
                series = retrievals.setdefault(tag, {})
                for key in strata:
                    dest = series.setdefault(key, dict(counts=Counter(), F_minus_W=Counter()))
                    dest["counts"].update(totals)
                    dest["F_minus_W"].update(pair)
                if not within and k == 10 and name == "strict":
                    paper_counts[row["paper_id"]].append(pair["G_net"])
    for key, c in summary.items():
        c["questions"] = len(questions[key])
        c["papers"] = len(papers[key])
        for category in ("same", "nested", "disjoint", "overlap"):
            c.setdefault("pairs_" + category, 0)
    result = {"answer_type_combinations": types, "strata": summary, "retrieval": retrievals}
    if paper_counts:
        result["primary_bootstrap"] = bootstrap(paper_counts)
    return result


def exhaust():
    """Independent oracle: enumerate covers, then deduplicate identical truth tables per code."""
    result = []
    for n in range(1, 5):
        u = (1 << n) - 1
        possible = defaultdict(set)
        examined = 0
        for subset in range(1, 1 << u):
            rows = [g for g in range(1, u + 1) if subset & (1 << (g - 1))]
            union = set().union(*({i for i in range(n) if g >> i & 1} for g in rows))
            if len(union) != n:
                continue
            examined += 1
            table = tuple(int(any((x | g) == x for g in rows)) for x in range(u + 1))
            # Obtain codes directly from truth values, without enumerating minimal groups again.
            m = sum(1 << i for i in range(n) if not table[u ^ (1 << i)])
            p = sum(1 << i for i in range(n) if table[1 << i])
            c = m if table[m] else 0
            codes = encode(rows)
            require(codes == dict(U=u, C=c, M=m, P=p), "code disagreement")
            for key, value in codes.items():
                possible[key, value].add(table)
        checks = 0
        for (key, value), tables in possible.items():
            require(for_all(u, key, value) == (len(tables) == 1), "all-subsets oracle")
            for x in range(u + 1):
                v = [t[x] for t in tables]
                require(at_prefix(u, key, value, x) == (min(v), max(v)), "prefix oracle")
                for y in range(u + 1):
                    d = [t[x] - t[y] for t in tables]
                    require(pair_bounds(u, key, value, x, y) == (min(d), max(d)), "pair oracle")
                    checks += 1
        result.append({"n": n, "cover_families": examined, "predicates": len(possible["U", u]),
                       "mark_values": len(possible), "ordered_pair_checks": checks})
    require(sum(r["cover_families"] for r in result) == 32412, "cover count")
    require([r["predicates"] for r in result] == [1, 4, 18, 166], "predicate count")
    return result


def fixtures():
    mock = dict(title="Title", abstract="Abs", figures_and_tables=[dict(caption="Cap")],
                full_text=[dict(section_name="Head", paragraphs=["first", "", "same", "same"]),
                           dict(section_name="Part", paragraphs=["two  words", "ab ab", "ab"])])
    p = Paper(mock)
    require(p.locate("first") == ("unique_body", 0), "unique")
    require(p.locate("same") == ("ambiguous_body", None), "duplicated")
    require(p.locate("two words") == ("whitespace_only", None), "whitespace")
    require(p.locate("Two  words") == ("missing", None), "case-sensitive")
    require(p.locate("FLOAT SELECTED: sample") == ("figure_table", None), "float")
    require(p.locate("Cap") == ("figure_table", None), "caption")
    require(all(p.locate(s)[0] == "non_body" for s in ("Head", "Title", "Abs")), "non-body")
    require(p.rank("ab ab") == p.rank("ab") == (4, 5, 0, 1, 2, 3), "BM25")
    require(p.rank("unused") == tuple(range(6)), "ties")
    anchors = (2, 5, 1, 0, 3, 4)
    require(windows(anchors, p.sections, k=3) ==
            {"B": (2, 5, 1), "F": (2, 3, 4), "L": (2, 1, 0), "W": (2, 1, 3)}, "windows")
    require(windows(anchors, p.sections, True, 3)["F"] == (2, 5, 1), "sections")
    no = dict(unanswerable=False, yes_no=False, extractive_spans=[], free_form_answer="",
              evidence=["first", "first"])
    require(signature(no) == ("boolean", False), "boolean")
    require(signature(dict(no, yes_no=None, free_form_answer="  A bc ")) == ("free", "a bc"), "free")
    require(signature(dict(no, yes_no=None, extractive_spans=["b", "a"])) ==
            ("extractive", ("b", "a")), "extractive")
    stats = defaultdict(Counter)
    ann = dict(answer=no, worker_id="w")
    require(assess(p, ann, stats)[1:3] == (set(), (0,)), "duplicate items")
    invalid = dict(ann, answer=dict(no, evidence=["first", "same"]))
    require(assess(p, invalid, stats)[1] == {"ambiguous_body"}, "partial bad")
    return "passed"


def audit(result):
    """Bookkeeping and semantic invariants on published aggregates, without accessing input."""
    st = result["source"]
    require(sum(st["questions_first"].values()) == st["total"]["questions"] == 1005, "Q count")
    require(sum(st["annotations_first"].values()) == st["total"]["annotations"], "A count")
    require(sum(st["evidence_status"].values()) == st["total"]["items"], "E count")
    require(st["body"]["raw_paragraphs"] == st["body"]["empty_paragraphs"] + st["body"]["body_paragraphs"],
            "paragraph count")
    cohorts = result["cohorts"]
    strict = cohorts["strict"]["strata"]["all"]
    require(strict["units"] == st["questions_first"]["eligible"], "strict")
    require(strict["several_workers"] == cohorts["strict_multi"]["strata"]["all"]["units"], "multi")
    require(cohorts["mixed"]["strata"]["all"]["units"] == st["questions_first"]["answer_disagreement"],
            "mixed")
    require(cohorts["legal_signature"]["strata"]["all"]["annotations"]
            == st["annotations_first"]["eligible"], "signature")
    for name, cohort in cohorts.items():
        strata = cohort["strata"]
        require(sum(cohort["answer_type_combinations"].values()) == strata["all"]["units"], "type stats")
        require(strata["all"]["units"] == strata["n=1"]["units"] + strata["n>=2"]["units"]
                and strata["n>=2"]["units"] == strata["n=2"]["units"] + strata["n>=3"]["units"],
                "strata sizes")
        for key, summary in strata.items():
            num = summary["units"]
            require(summary["papers"] <= summary["questions"] <= num, "denominators")
            if name != "legal_signature":
                require(summary["questions"] == num, "question count")
            require(summary["one_union_group_C_zero"] == 0
                    and summary["one_union_group_C_exact"] == summary["one_union_group_M_exact"] == num,
                    "single-family control")
            if key == "n>=3":
                require(summary["observed_C_exact"] + summary["observed_C_zero"] == num, "C count")
            for tag, series in cohort["retrieval"].items():
                c, d = series[key]["counts"], series[key]["F_minus_W"]
                require(c["units"] == num and 0 <= c["under_k"] <= num, "retrieval denominator")
                for method in OFFSETS:
                    require(0 <= c[method + "_ALL"] <= c[method + "_G"] <= c[method + "_ANY"] <= num,
                            "aggregate hit order")
                    for code in MARKS:
                        require(summary["observed_" + code + "_exact"] <= c[method + "_" + code + "_resolved"]
                                <= num, "resolved count")
                for obj in OBJECTIVES:
                    require(d[obj + "_wins"] - d[obj + "_losses"] == d[obj + "_net"]
                            == c["F_" + obj] - c["W_" + obj], "net difference")
                for code in MARKS:
                    require(d["U_low"] <= d[code + "_low"] <= d["G_net"] <= d[code + "_high"]
                            <= d["U_high"], "aggregate bounds")
        for group in ("all", "n>=2", "n>=3"):
            parts = [s for s in strata if s.startswith("n=") and int(s[2:]) >=
                     {"all": 1, "n>=2": 2, "n>=3": 3}[group]]
            for column in strata[group]:
                if column not in ("papers", "questions"):
                    require(sum(strata[s][column] for s in parts) == strata[group][column], "strata rollup")
            for series in cohort["retrieval"].values():
                for block in ("counts", "F_minus_W"):
                    for column in series[group][block]:
                        require(sum(series[s][block][column] for s in parts) == series[group][block][column],
                                "retrieval rollup")
    return "passed"


def compact_tables(result):
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(["cohort", "stratum", "family", "units", "questions", "papers",
                     "multiple_distinct_sets", "C_zero", "C_zero_pct"] +
                    [s for key in MARKS for s in (key + "_exact", key + "_pct")])
    for name in ALL_UNITS:
        for st, counts in sorted(result["cohorts"][name]["strata"].items()):
            den = counts["units"]
            for source in ("observed", "one_union_group"):
                keys = ["C_zero"] + [k + "_exact" for k in MARKS]
                vals = [counts[source + "_" + k] for k in keys]
                writer.writerow([name, st, source, den, counts["questions"], counts["papers"],
                                 counts["alternative_sets"] if source == "observed" else 0] +
                                [s for x in vals for s in (x, f"{100*x/den:.4f}")])
    yield "markers.csv", buf.getvalue().encode()
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(["cohort", "stratum", "ranking", "method", "units", "avg_tokens",
                     "G", "G_pct", "ALL", "ANY", "G_unreachable", "ALL_unreachable", "under_k"] +
                    [s for key in MARKS for s in (key + "_resolved", key + "_resolved_pct")])
    for name in ALL_UNITS:
        for tag, series in sorted(result["cohorts"][name]["retrieval"].items()):
            for st, items in sorted(series.items()):
                t = items["counts"]
                den = t["units"]
                for m in OFFSETS:
                    g = t[m + "_G"]
                    vals = [t[m + "_" + k + "_resolved"] for k in MARKS]
                    writer.writerow([name, st, tag, m, den, f"{t[m + '_tokens']/den:.4f}",
                                     g, f"{100*g/den:.4f}", t[m + "_ALL"], t[m + "_ANY"],
                                     t["G_unreachable"], t["ALL_unreachable"], t["under_k"]] +
                                    [s for x in vals for s in (x, f"{100*x/den:.4f}")])
    yield "windows.csv", buf.getvalue().encode()


def verify_tables(result, write=False):
    for filename, data in compact_tables(result):
        path = HERE / filename
        if write:
            path.write_bytes(data)
        else:
            require(path.read_bytes().replace(b"\r\n", b"\n") == data, filename + " mismatch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--download", action="store_true", help="fetch pinned public archive if absent")
    parser.add_argument("--write", action="store_true", help="write computed aggregates after validation")
    parser.add_argument("--test-only", action="store_true", help="check fixtures, math and saved totals offline")
    args = parser.parse_args()
    verify_plan()
    output = HERE / "results.json"
    checks = {"enumeration": exhaust(), "fixtures": fixtures()}
    if args.test_only:
        saved = json.loads(output.read_bytes())
        require(saved["tests"] == checks, "self-test digest")
        audit(saved)
        verify_tables(saved)
        print("PASS: protocol, exhaustive masks, fixtures, aggregate checks. No source text loaded.")
        return
    stats = defaultdict(Counter)
    units = list(iter_units(load_dev(args.download), stats))
    for scope in ("questions", "annotations"):
        for r in REASONS + ("eligible",):
            if scope == "annotations" and r in ("no_annotation", "answer_disagreement"):
                continue
            stats[scope + "_first"].setdefault(r, 0)
            if r != "eligible":
                stats[scope + "_overlap"].setdefault(r, 0)
    for r in ("blank_item", "figure_table", "non_body", "ambiguous_body", "whitespace_only",
              "missing", "unique_body"):
        stats["evidence_status"].setdefault(r, 0)
    result = {"protocol_lf_sha256": PLAN_SHA, "archive_sha256": ARCHIVE_SHA, "dev_sha256": DEV_SHA,
              "source": stats, "tests": checks, "cohorts": {}}
    for name in ALL_UNITS:
        result["cohorts"][name] = ranked_subset((row for row in units if row["cohort"] == name), name)
    audit(result)
    verify_tables(result, args.write)
    report = (json.dumps(result, sort_keys=True, ensure_ascii=False, indent=2) + "\n").encode()
    if args.write:
        output.write_bytes(report)
    else:
        require(report == output.read_bytes().replace(b"\r\n", b"\n"), "published result mismatch")
    print("PASS: dev, protocol, enumeration, aggregate checks, " +
          ("written " if args.write else "matched ") + sha256(report).hexdigest())
    print("Strict primary", json.dumps(result["cohorts"]["strict"]["primary_bootstrap"]))


if __name__ == "__main__":
    main()
