"""Post hoc QuAC controls. No raw dialog, per-turn prediction, or index is exported."""
from __future__ import annotations

import argparse
from bisect import bisect_right
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "quac"
sys.dont_write_bytecode = True
sys.path.insert(0, str(BASE))
import run as source

PROTOCOL_SHA = "bbe225b690e4e57ce06ffcccefbcc5b30907d0ae64302b92d38c81f2debd0dc5"
CENTERS = ("A", "B", "Q", "R", "P", "T", "N")
EXACT = ("front", "balanced", "back", "front_cap_balanced", "front_cap_BF",
         "front_shift", "balanced_shift", "front_abstain", "balanced_abstain", "back_abstain")
SYSTEMS = tuple(f"{m}.{w}" for m in CENTERS for w in source.METHODS) + EXACT
POS = {k: i for i, k in enumerate(SYSTEMS)}
INTERACTIONS = (("B","N"), ("B","R"), ("B","Q"), ("B","P"), ("P","A"), ("P","T"))
ANCHOR_PAIRS = (("front","B.F"), ("balanced","B.F"), ("back","B.F"),
                ("front","balanced"), ("front","back"), ("front_cap_balanced","balanced"),
                ("front_cap_BF","B.F"), ("front_shift","balanced_shift"),
                ("front_shift","B.F"), ("balanced_shift","B.F"),
                ("front_abstain","B.F"), ("balanced_abstain","B.F"))
FOCUS = (("B.F","B.W"), ("N.F","N.W"), ("B.F_cap_W","B.W"), ("N.F_cap_W","N.W"),
         ("front","B.F"), ("front","balanced"), ("front_cap_BF","B.F"),
         ("front_cap_balanced","balanced"), ("front_shift","balanced_shift"))
PAIRS = (tuple((f"{c}.{m}", f"{c}.W") for c in CENTERS for m in ("F","F_cap_W"))
         + tuple((f"{c}.F", "B.F") for c in CENTERS if c != "B") + ANCHOR_PAIRS)


@dataclass(frozen=True)
class Anchor:
    status: str
    owner: int | None = None
    offset: int | None = None
    sentences: tuple = ()


class Lookup:
    """The only input to find() is the visible previous string, never its gold position."""
    def __init__(self, index):
        self.index = index
        self.starts = []
        start = 0
        for doc in index.docs:
            assert "\0" not in doc
            self.starts.append(start)
            start += len(doc) + 1
        self.full = "\0".join(index.docs)
        self.cache = {}

    def find(self, raw):
        if raw in self.cache:
            return self.cache[raw]
        if not raw or raw.strip() == source.NA:
            return Anchor("unanswerable")
        if not raw.strip() or "\0" in raw:
            return Anchor("unmatched")
        start = self.full.find(raw)
        if start == -1:
            result = Anchor("unmatched")
        elif self.full.find(raw, start+1) != -1:
            result = Anchor("multiple")
        else:
            owner = bisect_right(self.starts, start) - 1
            offset = start - self.starts[owner]
            text = self.index.docs[owner]
            assert text[offset:offset+len(raw)] == raw
            lo = offset + len(raw) - len(raw.lstrip())
            hi = offset + len(raw.rstrip())
            anchors = tuple(sid for sid in self.index.locations[text]
                            if lo < self.index.spans[sid][1] and hi > self.index.spans[sid][0])
            assert anchors and self.index.spans[anchors[0]][0] <= lo < self.index.spans[anchors[0]][1]
            result = Anchor("unique", owner, offset, anchors)
        self.cache[raw] = result
        return result


def limited(index, sequence, budget):
    out = []
    for sid in sequence:
        if index.cost[sid] <= budget:
            out.append(sid)
            budget -= index.cost[sid]
    return tuple(out)


def exact_predictions(index, anchor, fallback):
    if anchor.status != "unique":
        return (fallback,) * 7 + ((),) * 3
    doc = index.docs[anchor.owner]
    ids = index.locations[doc]
    center = anchor.sentences[0] - ids[0]
    assert ids[center] == anchor.sentences[0]

    def window(left, shift=False):
        start = center - left
        if shift:
            start = min(max(0, start), max(0, len(ids)-10))
        seq = ids[max(0, start):min(len(ids), start + 10)]
        assert anchor.sentences[0] in seq and len(set(seq)) == len(seq) <= 10
        assert all(index.owner[i] == anchor.owner for i in seq)
        if shift:
            assert len(seq) == min(len(ids), 10)
        return seq

    f, w, l = window(0), window(4), window(9)
    cap_w = limited(index, f, sum(index.cost[i] for i in w))
    cap_bf = limited(index, f, sum(index.cost[i] for i in fallback))
    return f, w, l, cap_w, cap_bf, window(0,True), window(4,True), f, w, l


def predict(index, lookup, stream):
    """Question and prior answer text stream. No dialog id, gold answer or paragraph id."""
    b = np.zeros(index.n)
    q = np.zeros(index.n)
    r = np.zeros(index.n)
    for t, (question, previous) in enumerate(stream):
        cur = index.score(question)
        prev = index.score(previous) if previous is not None else np.zeros(index.n)
        n = cur + .25 * b
        b = cur + .5 * (prev + .5 * b)
        q = cur + .25 * q
        r = .5 * prev + .25 * r
        if t == 0:
            continue
        assert np.allclose(b, q+r, atol=1e-11, rtol=0)
        assert np.allclose(b, n+.5*prev, atol=1e-11, rtol=0)
        scores = (cur, b, q, cur+r, cur+.5*prev, prev, n)
        outputs = []
        first = None
        for c, score in zip(CENTERS, scores, strict=True):
            rank = source.top(score)
            if c == "B":
                first = rank[0]
            windows, _ = index.windows(rank)
            outputs.extend(windows)
        anchor = lookup.find(previous)
        outputs.extend(exact_predictions(index, anchor, outputs[POS["B.F"]]))
        assert len(outputs) == len(SYSTEMS)
        yield anchor, first, outputs, bool(np.max(prev) == 0)


@dataclass
class Row:
    dialog: int
    tags: set
    complete: list
    overlap: list
    costs: list
    counts: list


def collect(data, protect):
    paragraphs = [(source.body(p["context"]), a["title"], a["section_title"], p["qas"])
                  for a in data for p in a["paragraphs"]]
    index = source.Index(paragraphs, protect)
    lookup = Lookup(index)
    assert len(index.docs) == 1000
    rows = []
    totals = Counter(sentences=index.n, documents=len(index.docs), unanswerable=0,
                     unmatched=0, multiple=0, unique=0, verified_unique_offset=0,
                     previous_zero_scores=0, anchor_last_nine_sentences=0)
    directions = Counter(earlier=0, same=0, ahead_1_to_2=0, ahead_3_to_9=0, ahead_10_or_more=0)
    for d, (text, _, _, qas) in enumerate(paragraphs):
        # Freeze all predictions before accessing gold metadata for this dialog.
        systems = list(predict(index, lookup, source.visible_stream(qas)))
        assert len(systems) == len(qas) - 1
        for t, (anchor, top1, outputs, zero) in enumerate(systems, 1):
            refs = qas[t]["answers"]
            groups = [loc[0] for ref in refs if (loc := index.locate(text, ref)[0]) is not None]
            if not groups:
                continue
            tags = {"all"}
            if len(groups) == len(refs) and len(set(groups)) == 1:
                tags.add("strict")
            totals[anchor.status] += 1
            totals["previous_zero_scores"] += zero
            if anchor.status == "unique":
                previous = qas[t-1]["orig_answer"]
                true_prev = index.locate(text, previous)[0]
                assert true_prev and anchor.offset == previous["answer_start"]
                assert index.docs[anchor.owner] == text and frozenset(anchor.sentences) == true_prev[0]
                totals["verified_unique_offset"] += 1
                tags.add("unique")
                tags.add("unique_top_hits_prior" if top1 in anchor.sentences else "unique_top_misses_prior")
                tags.add("unique_top_in_doc" if index.owner[top1] == anchor.owner else "unique_top_outside_doc")
                current = index.locate(text, qas[t]["orig_answer"])[0]
                assert current
                delta = min(current[0]) - anchor.sentences[0]
                name = ("earlier" if delta < 0 else "same" if delta == 0 else
                        "ahead_1_to_2" if delta <= 2 else "ahead_3_to_9" if delta <= 9
                        else "ahead_10_or_more")
                directions[name] += 1
                totals["anchor_last_nine_sentences"] += int(len(outputs[POS["front"]]) < 10)
            else:
                tags.add("not_unique")
                tags.add("no_answer" if anchor.status == "unanswerable" else "no_unique_string")
            union = set.union(*(set(s) for s in groups))
            complete = [int(any(g.issubset(o) for g in groups)) for o in outputs]
            overlap = [int(not union.isdisjoint(o)) for o in outputs]
            amounts = [sum(index.cost[i] for i in o) for o in outputs]
            counts = list(map(len, outputs))
            assert amounts[POS["front_cap_balanced"]] <= amounts[POS["balanced"]]
            assert amounts[POS["front_cap_BF"]] <= amounts[POS["B.F"]]
            assert counts[POS["front_shift"]] == counts[POS["balanced_shift"]]
            rows.append(Row(d, tags, complete, overlap, amounts, counts))
    assert len(rows) == 4935 and len({r.dialog for r in rows}) == 993
    assert sum(totals[k] for k in ("unanswerable","unmatched","multiple","unique")) == len(rows)
    assert totals["unique"] == totals["verified_unique_offset"] == sum(directions.values())
    return rows, {**totals, "current_vs_prior_first_sentence": dict(directions)}


def summarize(rows, tag):
    sample = [r for r in rows if tag in r.tags]
    if not sample:
        return {"n": 0}
    dialogs = [r.dialog for r in sample]
    full = np.array([r.complete for r in sample], dtype=np.int16)
    any_hits = np.array([r.overlap for r in sample], dtype=np.int16)
    size = np.array([r.counts for r in sample], dtype=np.int16)
    cost = np.array([r.costs for r in sample], dtype=np.int64)
    assert (full <= any_hits).all()
    n = len(sample)
    main = tag == "all"
    contrasts = {}
    stats = {}
    for k, system in enumerate(SYSTEMS):
        if not main and system not in ("B.F","B.W","B.F_cap_W","N.F","N.W",*EXACT[:7]):
            continue
        hits = int(full[:,k].sum())
        stats[system] = {"complete": hits, "complete_pct": round(hits * 100/n,6),
                         "any": int(any_hits[:,k].sum()),
                         "mean_body_words": round(float(cost[:,k].mean()),6),
                         "mean_sentences": round(float(size[:,k].mean()),6)}
    for left,right in (PAIRS if main else FOCUS):
        contrasts[f"{left}_vs_{right}"] = full[:,POS[left]] - full[:,POS[right]]
    pair_count = len(contrasts)
    for c1,c2 in (INTERACTIONS if main else INTERACTIONS[:1]):
        for variant in ("F", "F_cap_W"):
            contrasts[f"{c1}_minus_{c2}.{variant}_vs_W"] = (
                contrasts[f"{c1}.{variant}_vs_{c1}.W"] - contrasts[f"{c2}.{variant}_vs_{c2}.W"])
    ci = source.intervals(dialogs, np.column_stack(list(contrasts.values())))
    table = {}
    for j,(name,delta) in enumerate(contrasts.items()):
        win = int((delta > 0).sum())
        loss = int((delta < 0).sum())
        net = int(delta.sum())
        if j < pair_count:
            assert win - loss == net
        table[name] = {"net": net, "win_turns": win, "loss_turns": loss,
                       "difference_pp": round(100 * net / n, 6),
                       "ci95_pp": ci[j].round(6).tolist()}
    return {"n": n, "dialogues": len(set(dialogs)), "metrics": stats, "contrasts": table}


def validate(result, original, reconstruction):
    main = result["subsets"]["all"]
    assert main["n"] == original["subsets"]["all"]["n"]
    for c in ("A","B","Q","P"):
        for method in ("W","F","F_cap_W"):
            observed = main["metrics"][f"{c}.{method}"]
            assert all(observed[key] == value for key,value in
                       reconstruction["totals"][c][method].items())
        for method in ("F","F_cap_W"):
            observed = main["contrasts"][f"{c}.{method}_vs_{c}.W"]
            expected = reconstruction["contrasts"][f"{c}.{method}_minus_W"]
            assert observed["net"] == expected["net"] and observed["win_turns"] == expected["win"]
            assert observed["loss_turns"] == expected["loss"] and observed["ci95_pp"] == expected["ci95_dialogue_pp"]
    assert result["subsets"]["strict"]["n"] == original["subsets"]["unanimous_group"]["n"]
    for tags in (("unique", "not_unique"),
                 ("unique_top_hits_prior", "unique_top_misses_prior", "not_unique"),
                 ("unique_top_in_doc", "unique_top_outside_doc", "not_unique")):
        sub = [result["subsets"][tag] for tag in tags]
        assert sum(t["n"] for t in sub) == main["n"]
        for key in ("B.F_vs_B.W", "front_vs_B.F", "B_minus_N.F_vs_W"):
            assert sum(t["contrasts"][key]["net"] for t in sub if t["n"]) == main["contrasts"][key]["net"]


def digest(path):
    return source.sha(path.read_bytes().replace(b"\r\n", b"\n"))


def main():
    if not __debug__:
        raise RuntimeError("Do not disable checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--offline", action="store_true")
    args = parser.parse_args()
    assert digest(HERE / "PROTOCOL.md") == PROTOCOL_SHA
    original = json.loads((BASE / "results.json").read_text(encoding="utf-8"))
    reconstruction = json.loads((BASE / "audit.json").read_text(encoding="utf-8"))
    assert digest(BASE / "run.py") == original["script_sha256_lf"]
    assert digest(BASE / "results.json") == reconstruction["main_json_sha256_lf"]
    data = source.load_data(args.offline)
    out = {"source_url": source.URL, "source_sha256": source.SHA256,
           "script_sha256_lf": digest(Path(__file__)), "protocol_sha256_lf": PROTOCOL_SHA,
           "previous_results_sha256_lf": digest(BASE / "results.json"),
           "previous_audit_sha256_lf": digest(BASE / "audit.json"),
           "seed": source.SEED, "reps": source.REPS, "centers": CENTERS}
    for label, protect in (("punctuation",False), ("protected",True)):
        rows, counts = collect(data, protect)
        print(label, counts, flush=True)
        tags = sorted(set().union(*(row.tags for row in rows)))
        sub = {tag: summarize(rows, tag) for tag in tags}
        result = {"selection": counts, "subsets": sub}
        validate(result, original[label], reconstruction[label])
        out[label] = result
        for key in ("B_minus_N.F_vs_W", "front_vs_B.F"):
            print(label, key, sub["all"]["contrasts"][key], flush=True)
    path = HERE / "results.json"
    encoded = json.dumps(out, ensure_ascii=False, indent=2) + "\n"
    if args.check:
        assert path.read_text(encoding="utf-8") == encoded
        print("All aggregate results match.")
    else:
        path.write_text(encoded, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
