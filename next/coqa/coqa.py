"""CoQA v1.0 development-set evidence retrieval. No rationale is used for ranking."""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import re
import string
import sys
from urllib.request import urlopen

import numpy as np

HERE = Path(__file__).resolve().parent
DATA = HERE / ".cache" / "coqa-dev-v1.0.json"
URL = "https://nlp.stanford.edu/data/coqa/coqa-dev-v1.0.json"
MIRROR = "https://downloads.cs.stanford.edu/nlp/data/coqa/coqa-dev-v1.0.json"
SHA256 = "dfa367a9733ce53222918d0231d9b3bedc2b8ee831a2845f62dfc70701f2540a"
PROTOCOL = "e69da23ee7716431bf4a2d87ba2debec32da485272c94b9741a66b8408429dcd"
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / "quac_mechanism"))
sys.path.insert(0, str(HERE.parent / "quac"))
import run as base
from mechanism import Lookup, limited

CENTERS = ("A", "B", "Q", "R")
SINGLES = ("10","pm","10_shift","pm_shift","10_cap_pm","10_shift_cap_pm",
           "10_cap_BF","pm_cap_BF","10_shift_cap_BF","pm_shift_cap_BF")
EXACT = ("E10","Epm","E10_no_fallback","Epm_no_fallback")
NAMES = (tuple(f"{c}.{m}" for c in CENTERS for m in base.METHODS)
         + tuple(c+w for c in ("B","R") for w in SINGLES) + EXACT)
POS = {name:i for i,name in enumerate(NAMES)}
PAIRS = (tuple((f"{c}.{variant}", f"{c}.W") for c in ("B","A","Q","R") for variant in ("F","F_cap_W"))
         + (("B.F","B.raw"), ("B.F","Q.F"), ("B.F","A.F"))
         + tuple((c+w, "B.F") for c in ("B","R") for w in SINGLES if "cap_pm" not in w)
         + tuple((c+"10"+shift+limit,c+"pm"+shift) for c in ("B","R")
                 for shift in ("","_shift") for limit in ("","_cap_pm"))
         + (("E10","B.F"), ("Epm","B.F"), ("E10","Epm")))
FOCUS = (("B.F","B.W"), ("B.F_cap_W","B.W"), ("Q.F","Q.W"), ("Q.F_cap_W","Q.W"),
         ("B10","B.F"), ("R10","B.F"), ("B10","Bpm"), ("B10_shift","Bpm_shift"),
         ("B10_cap_BF","B.F"), ("R10_cap_BF","B.F"), ("E10","B.F"))
REMOVE_PUNCT = str.maketrans("", "", string.punctuation)


def retrieve(offline):
    if not DATA.exists():
        if offline:
            raise FileNotFoundError("Run once without --offline to fetch the pinned Stanford file.")
        errors = []
        for url in (MIRROR, URL):
            try:
                with urlopen(url, timeout=90) as response:
                    raw = response.read()
                if base.sha(raw) != SHA256:
                    raise ValueError("File digest differs from the public dev v1.0 checksum.")
            except (OSError,ValueError) as error:
                errors.append(str(error))
                continue
            DATA.parent.mkdir(exist_ok=True)
            DATA.write_bytes(raw)
            break
        else:
            raise RuntimeError(errors)
    raw = DATA.read_bytes()
    if len(raw) != 9_090_845 or base.sha(raw) != SHA256:
        raise ValueError("Incorrect CoQA corpus checksum.")
    return json.loads(raw)["data"]


def normalize(text):
    lower = text.lower().strip()
    reduced = re.sub(r"\b(a|an|the)\b", " ", lower.translate(REMOVE_PUNCT))
    return " ".join(reduced.split()) or lower


def visible(dialog):
    # Hidden labels are not passed to the ranker. Even a later excluded turn is visible history.
    earlier = None
    for question, answer in zip(dialog["questions"], dialog["answers"], strict=True):
        yield question["input_text"], earlier
        earlier = answer["input_text"]


def anchor_window(index, top, before, shift):
    seq = index.locations[index.docs[index.owner[top]]]
    start = top - seq[0] - before
    if shift:
        start = min(max(0, start), max(0, len(seq) - 10))
    chosen = seq[max(0, start):min(start+10, len(seq))]
    assert top in chosen and len(chosen) <= 10 and len(set(chosen)) == len(chosen)
    assert all(index.owner[j] == index.owner[top] for j in chosen)
    if shift:
        assert len(chosen) == min(10, len(seq))
    return chosen


def cost(index, seq):
    return sum(index.cost[j] for j in seq)


def single_variants(index, first, bf_budget):
    f,w,fs,ws = (anchor_window(index, first, distance, move)
                 for move in (False,True) for distance in (0,4))
    out = (f,w,fs,ws,limited(index, f, cost(index,w)),limited(index, fs, cost(index,ws)),
           *(limited(index, seq, bf_budget) for seq in (f,w,fs,ws)))
    assert all(cost(index, seq) <= bf_budget for seq in out[6:])
    assert cost(index,out[4]) <= cost(index,w) and cost(index,out[5]) <= cost(index,ws)
    return out


def predict(index, lookup, stream):
    b = np.zeros(index.n)
    q = np.zeros(index.n)
    for t, (question, previous) in enumerate(stream):
        now = index.score(question)
        prior = index.score(previous) if previous is not None else np.zeros(index.n)
        b = now + .5 * (prior + .5 * b)
        q = now + .25 * q
        if t == 0:
            continue
        outputs, zero, tops = [], [], {}
        for name, scores in zip(CENTERS, (now,b,q,prior), strict=True):
            rank = base.top(scores)
            tops[name] = rank[0]
            windows, _ = index.windows(rank)
            outputs.extend(windows)
            zero.append(int(scores.max() == 0))
        bf = outputs[POS["B.F"]]
        for key in ("B","R"):
            outputs.extend(single_variants(index, tops[key], cost(index,bf)))
        prev_class = normalize(previous)
        raw = "" if prev_class == "unknown" else previous
        match = lookup.find(raw)
        if match.status == "unique":
            anchor = match.sentences[0]
            f, w = (anchor_window(index, anchor, off, False) for off in (0,4))
            outputs.extend((f,w,f,w))
        else:
            outputs.extend((bf,bf,(),()))
        assert len(outputs) == len(NAMES)
        yield outputs, zero, match.status, prev_class in {"yes","no","unknown"}


def rationale(index, story, answer):
    raw = answer.get("span_text","")
    start, end = answer.get("span_start"), answer.get("span_end")
    if not isinstance(start,int) or not isinstance(end,int) or not (0 <= start < end <= len(story)):
        return None, "offset_invalid"
    if story[start:end] != raw:
        return None, "span_text_mismatch"
    if not raw.strip():
        return None, "blank_rationale"
    lo = start + len(raw) - len(raw.lstrip())
    hi = start + len(raw.rstrip())
    group = frozenset(j for j in index.locations[story]
                      if index.spans[j][0] < hi and index.spans[j][1] > lo)
    if not group or index.spans[min(group)][0] > lo or index.spans[max(group)][1] < hi:
        return None, "uncovered"
    return group, "ok"


def judge(index, story, turn, original, others):
    if original.get("turn_id") != turn:
        return None, "turn_mismatch"
    text = normalize(original.get("input_text", ""))
    if text in ("","unknown"):
        return None, "original_unknown_or_empty"
    group, state = rationale(index, story, original)
    if group is None:
        return None, state
    raw = original["span_text"].strip()
    if story.find(raw, story.find(raw)+1) >= 0:
        return group, "ambiguous_rationale"
    if len(others) != 3 or any(a.get("turn_id") != turn for a in others):
        return group, "missing_additional"
    labels = [normalize(a.get("input_text","")) for a in others]
    if any(x in ("","unknown") for x in labels):
        return group, "additional_unknown_or_empty"
    if any(x != text for x in labels):
        return group, "natural_answers_disagree"
    for a in others:
        if not a.get("span_text","").strip() and a.get("span_start",-1) == a.get("span_end",-1) == -1:
            continue
        other, _ = rationale(index, story, a)
        if other is None:
            return group, "additional_span_invalid"
        if group != other:
            return group, "rationale_groups_disagree"
    return group, "strict"


@dataclass
class Row:
    key: tuple
    article: int
    source: str
    strict: bool
    short: bool
    complete: list
    overlap: list
    costs: list
    sizes: list
    zeros: list
    exact: str


def collect(data, protect):
    # No domain names, file names or answer text in this index.
    index = base.Index([(d["story"], "", "", ()) for d in data], protect)
    assert len(index.docs) == 499
    lookup = Lookup(index)
    labels = Counter({tag:0 for tag in (
        "turn_mismatch","original_unknown_or_empty","offset_invalid","span_text_mismatch",
        "blank_rationale","uncovered","ambiguous_rationale","missing_additional",
        "additional_unknown_or_empty","natural_answers_disagree","additional_span_invalid",
        "rationale_groups_disagree","strict")})
    counts = Counter(conversations=len(data), distinct_stories=len(index.docs), sentences=index.n,
                     broad_unreachable=0, strict_unreachable=0)
    rows = []
    for d, dialog in enumerate(data):
        predictions = list(predict(index, lookup, visible(dialog)))
        story = dialog["story"]
        assert len(predictions)+1 == len(dialog["questions"]) == len(dialog["answers"])
        counts["turns"] += len(predictions) + 1
        counts["first_turns"] += 1
        others = dialog["additional_answers"]
        assert len(others) == 3 and all(len(lst)==len(predictions)+1 for lst in others.values())
        for t,(outs, zero, exact, short) in enumerate(predictions, 1):
            turn = dialog["questions"][t]["turn_id"]
            refs = [lst[t] for lst in others.values()]
            group, label = judge(index, story, turn, dialog["answers"][t], refs)
            labels[label] += 1
            if group is None:
                continue
            strict = label == "strict"
            counts["broad_unreachable"] += int(len(group)>10)
            counts["strict_unreachable"] += int(strict and len(group)>10)
            counts["broad_multi"] += int(len(group)>1)
            counts["strict_multi"] += int(strict and len(group)>1)
            complete = [int(group.issubset(out)) for out in outs]
            overlap = [int(not group.isdisjoint(out)) for out in outs]
            sizes = list(map(len,outs))
            amounts = [cost(index,out) for out in outs]
            rows.append(Row((d,t),index.owner[min(group)],dialog["source"],strict,short,
                            complete,overlap,amounts,sizes,zero,exact))
    counts["broad"] = len(rows)
    counts["strict"] = sum(r.strict for r in rows)
    assert counts["turns"] == 7983 and counts["first_turns"] == 500
    assert sum(labels.values()) == 7483 and counts["strict"] == labels["strict"]
    assert counts["strict"] > 0 and 0 < counts["broad"] <= 7483
    return rows, {**counts, "noninitial_exclusive_reasons": dict(labels)}


def aggregate(sample, detailed):
    if not sample:
        return {"n": 0}
    full = np.array([r.complete for r in sample],dtype=np.int16)
    overlap = np.array([r.overlap for r in sample],dtype=np.int16)
    sizes = np.array([r.sizes for r in sample])
    amounts = np.array([r.costs for r in sample])
    zero = np.array([r.zeros for r in sample])
    dialogs = [r.key[0] for r in sample]
    stories = [r.article for r in sample]
    n = len(sample)
    assert (full <= overlap).all()
    metrics = {}
    for i,name in enumerate(NAMES):
        hits = int(full[:,i].sum())
        metrics[name] = {"complete": hits, "complete_pct": round(hits * 100/n,6),
                         "any": int(overlap[:,i].sum()),
                         "mean_body_words": round(float(amounts[:,i].mean()),6),
                         "mean_sentences": round(float(sizes[:,i].mean()),6)}
    comparisons = {}
    for left,right in (PAIRS if detailed else FOCUS):
        comparisons[f"{left}_vs_{right}"] = full[:,POS[left]] - full[:,POS[right]]
    for variant in ("F","F_cap_W"):
        comparisons[f"B_minus_Q.{variant}_vs_W"] = (
            comparisons[f"B.{variant}_vs_B.W"] - comparisons[f"Q.{variant}_vs_Q.W"])
    matrix = np.column_stack(list(comparisons.values()))
    intervals = base.intervals(dialogs,matrix)
    article_ci = base.intervals(stories,matrix[:,[0,1]]) if detailed else None
    table = {}
    for i, (key,delta) in enumerate(comparisons.items()):
        win, loss = int((delta>0).sum()), int((delta<0).sum())
        net = int(delta.sum())
        if not key.startswith("B_minus_Q"):
            assert net == win-loss
        table[key] = {"net": net, "win_turns": win, "loss_turns": loss,
                      "difference_pp": round(100*net/n,6), "ci95_pp": intervals[i].round(6).tolist()}
        if detailed and i < 2:
            table[key]["story_ci95_pp"] = article_ci[i].round(6).tolist()
    return {"n": n, "dialogues":len(set(dialogs)), "stories":len(set(stories)),
            "all_zero_center_turns":{c:int(zero[:,i].sum()) for i,c in enumerate(CENTERS)},
            "exact_previous_answer_status":dict(Counter(r.exact for r in sample)),
            "metrics":metrics,"contrasts":table}


def sha(path):
    return base.sha(path.read_bytes().replace(b"\r\n",b"\n"))


def study(offline):
    assert sha(HERE / "PROTOCOL.md") == PROTOCOL
    data = retrieve(offline)
    out = {"data_url":URL,"download_url":MIRROR,"data_sha256":SHA256,
           "python":sys.version.split()[0], "numpy":np.__version__,
           "protocol_sha256_lf":PROTOCOL, "main_sha256_lf":sha(Path(__file__)),
           "bm25_sha256_lf":sha(HERE.parent / "quac" / "run.py"),
           "lookup_sha256_lf":sha(HERE.parent / "quac_mechanism" / "mechanism.py"),
           "seed":base.SEED, "resamples":base.REPS}
    results = {}
    for label,protect in (("punctuation",False), ("protected",True)):
        rows, selection = collect(data, protect)
        results[label] = rows
        out[label] = {"selection":selection}
        print(label, selection, flush=True)
    common = set.intersection(*({r.key for r in rows if r.strict} for rows in results.values()))
    for label, rows in results.items():
        strict = [r for r in rows if r.strict]
        samples = {"strict":strict, "broad":rows, "both_strict":[r for r in strict if r.key in common],
                   "previous_yes_no_unknown":[r for r in strict if r.short],
                   "previous_other":[r for r in strict if not r.short]}
        for src in sorted({r.source for r in rows}):
            samples["domain_"+src] = [r for r in strict if r.source==src]
        subsets = {tag:aggregate(sample, tag in ("strict","broad")) for tag,sample in samples.items()}
        for family in (("previous_yes_no_unknown","previous_other"),
                       tuple(tag for tag in samples if tag.startswith("domain_"))):
            assert sum(subsets[tag]["n"] for tag in family) == len(strict)
            for pair in ("B.F_vs_B.W","B.F_cap_W_vs_B.W"):
                assert (sum(subsets[tag]["contrasts"][pair]["net"] for tag in family if subsets[tag]["n"])
                        == subsets["strict"]["contrasts"][pair]["net"])
        out[label]["subsets"] = subsets
        print(label, subsets["strict"]["contrasts"]["B.F_vs_B.W"], flush=True)
    return out


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions before running the checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    summary = study(args.offline)
    encoded = json.dumps(summary,ensure_ascii=False,indent=2)+"\n"
    path = HERE / "results.json"
    if args.check:
        assert path.read_text(encoding="utf-8") == encoded
        print("All CoQA aggregate results match.")
    else:
        path.write_text(encoded, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
