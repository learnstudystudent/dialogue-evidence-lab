"""Offline independent check for adjacent span retrieval at depth ten.

Run 'python -B neighbors.py' to verify. Only local frozen inputs and
independent.py are needed. No output stores per-turn data, text or IDs.
"""
import argparse
from collections import Counter
import json
from pathlib import Path

import numpy as np

from independent import Index, load, ten, tokens


HERE = Path(__file__).resolve().parent
STRATA = ("main", "single", "multi", "intersect", "disjoint", "no_previous_source")
SCHEMES = ("B", "W", "P")
BUDGETS = ("ten_spans", "capped_by_B_words")


def metadata(index, collection):
    position = {item: i for i, item in enumerate(index.keys)}
    words = [0] * index.n
    around = [[] for _ in range(index.n)]
    for domain, docs in collection.items():
        for document, doc in docs.items():
            spans = doc["spans"]
            order = sorted(spans, key=lambda s: (int(spans[s]["start_sp"]),
                                                  int(spans[s]["end_sp"]), s))
            ids = [position[domain, document, s] for s in order]
            for j, s in enumerate(order):
                center = ids[j]
                words[center] = len(tokens(spans[s]["text_sp"]))
                around[center] = [center] + ids[max(0, j - 1):j] + ids[j + 1:j + 2]
                assert all(index.keys[x][:2] == (domain, document) for x in around[center])
    assert all(around)
    return position, words, around


def ranked_centers(scores):
    # Boundary ties must be ranked by global string key order even for zeros.
    raw20 = float(np.partition(scores, -20)[-20])
    near = np.flatnonzero(scores >= raw20 - 1e-9)
    ordered = sorted(map(int, near), key=lambda i: (-round(float(scores[i]), 10), i))
    centers = ordered[:20]
    assert len(centers) == 20 and set(centers[:10]) == ten(scores)
    return centers


def windows(centers, around):
    expanded = [idx for c in centers for idx in around[c]]
    w = list(dict.fromkeys(expanded))[:10]
    p = list(dict.fromkeys(centers[:3] + expanded))[:10]
    assert len(set(w)) == len(set(p)) == 10 and p[:3] == centers[:3]
    # At most nine distinct spans can occur through center three. Moving
    # the three centers to the front changes only the scan order.
    assert set(w) == set(p)
    return {"B": centers[:10], "W": w, "P": p}


def cap(selected, words, limit):
    # Restrict the original ten in selection order. Never add a new candidate.
    kept = []
    for idx in selected:
        if words[idx] <= limit:
            kept.append(idx)
            limit -= words[idx]
    return kept


def retrieve(index, stream, words, around):
    """Emit retrievals on user turns without access to targets or reference labels."""
    decay = np.zeros(index.n, dtype=np.float64)
    answers = {}
    for t, (is_user, text) in enumerate(stream):
        decay = 0.5 * decay + index.score(text)
        if not is_user:
            continue
        raw = windows(ranked_centers(decay), around)
        budget = sum(words[x] for x in raw["B"])
        clipped = {m: cap(v, words, budget) for m, v in raw.items()}
        assert clipped["B"] == raw["B"]
        assert all(sum(words[x] for x in v) <= budget for v in clipped.values())
        answers[t] = raw, clipped
    return answers


def blank():
    return Counter(all=0, any=0, words=0, spans=0, gain_over_B=0, loss_to_B=0)


def evaluate(domain, turns, predictions, ids, words, groups):
    previous_docs = None
    agents = 0
    for i, turn in enumerate(turns):
        assert turn["turn_id"] == i + 1
        if turn["role"] != "agent":
            assert turn["role"] == "user"
            continue
        agents += 1
        refs = {(domain, x["doc_id"], x["id_sp"]) for x in turn["references"]}
        truth = {ids[k] for k in refs}
        current_docs = {(d, doc) for d, doc, _ in refs}
        if agents > 1 and i - 1 in predictions and truth:
            section = ("no_previous_source" if previous_docs is None else
                       "disjoint" if current_docs.isdisjoint(previous_docs) else "intersect")
            labels = ("main", "single" if len(truth) == 1 else "multi", section)
            for label in labels:
                groups[label]["turns"] += 1
            for budget, candidates in zip(BUDGETS, predictions[i - 1]):
                base_ok = truth.issubset(candidates["B"])
                for name, seq in candidates.items():
                    hit = truth.issubset(seq)
                    count = dict(all=int(hit), any=int(not truth.isdisjoint(seq)),
                                 words=sum(words[x] for x in seq), spans=len(seq),
                                 gain_over_B=int(hit and not base_ok),
                                 loss_to_B=int(base_ok and not hit))
                    for label in labels:
                        groups[label][budget][name].update(count)
        if current_docs:
            previous_docs = current_docs


def verify(groups):
    old = json.loads((HERE / "checks.json").read_bytes())["at10"]
    for label, group in groups.items():
        raw = group[BUDGETS[0]]
        limited = group[BUDGETS[1]]
        assert raw["B"] == limited["B"]
        if label != "single":
            reference = old["two_to_ten" if label == "multi" else label]
            assert group["turns"] == reference["turns"]
            assert raw["B"]["all"] == reference["B_all"]
            assert raw["B"]["any"] == reference["B_any"]
        for name in SCHEMES:
            assert raw[name]["spans"] == 10 * group["turns"]
            assert limited[name]["words"] <= raw["B"]["words"]
            for key in ("all", "any", "spans", "words"):
                assert limited[name][key] <= raw[name][key]
            for block in (raw, limited):
                row = block[name]
                assert 0 <= row["all"] <= row["any"] <= group["turns"]
                assert row["all"] - raw["B"]["all"] == row["gain_over_B"] - row["loss_to_B"]
    for split in (("single", "multi"), ("intersect", "disjoint", "no_previous_source")):
        assert groups["main"]["turns"] == sum(groups[label]["turns"] for label in split)
        for block in BUDGETS:
            for name, row in groups["main"][block].items():
                for key, val in row.items():
                    assert val == sum(groups[label][block][name][key] for label in split)


def run():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    chats, docs = load(offline=True)
    collection = docs["doc_data"]
    index = Index(collection)
    ids, words, around = metadata(index, collection)
    groups = {s: dict(turns=0, **{k: {m: blank() for m in SCHEMES} for k in BUDGETS})
              for s in STRATA}
    for domain, batch in chats["dial_data"].items():
        for chat in batch:
            turns = chat["turns"]
            stream = ((t["role"] == "user", t["utterance"]) for t in turns)
            predictions = retrieve(index, stream, words, around)
            evaluate(domain, turns, predictions, ids, words, groups)
    verify(groups)
    return groups


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    report = run()
    path = HERE / "neighbors.json"
    raw = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    if args.write:
        path.write_bytes(raw)
    if path.read_bytes() != raw:
        raise ValueError("Adjacent retrieval audit changed")
    print("PASS. Totals in order: all, any, words, gain over B, loss to B")
    for label in STRATA:
        print(label, report[label]["turns"])
        for budget in BUDGETS:
            results = {name: tuple(row[k] for k in ("all", "any", "words", "gain_over_B", "loss_to_B"))
                       for name, row in report[label][budget].items()}
            print(budget, results)
