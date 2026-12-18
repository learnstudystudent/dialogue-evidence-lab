"""Offline independent directional top-ten audit on both MultiDoc2Dial splits.

From project root: python -B frontiers/history_review/direction.py
The optional --write flag rebuilds only direction.json. No network, fitting,
bootstrap, duplicate filtering, raw data export or imports from main rankers.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

import numpy as np

from independent import Index, load, tokens
from neighbors import ranked_centers


HERE = Path(__file__).resolve().parent
TRAIN = HERE.parent / "dialogue_history" / ".cache" / "multidoc2dial_dial_train.json"
TRAIN_SHA256 = "c9a6ef2e0be22306429e0affa51c2ca164b2808a89a999e7756700170ed15d96"
OFFSETS = {"B": (0,), "W": (0, -1, 1), "F": (0, 1, 2), "L": (0, -1, -2)}
BUDGETS = ("ten_spans", "capped_by_B_words")
STRATA = ("main", "intersect", "disjoint", "no_previous_source")


def ordered_links(index, domains):
    """Use within-document coordinates, independently of the lexical rank order."""
    ids = {key: i for i, key in enumerate(index.keys)}
    local = {}
    word_count = {}
    for domain, docs in domains.items():
        for doc, content in docs.items():
            spans = content["spans"]
            span_ids = sorted(spans, key=lambda s: (int(spans[s]["start_sp"]),
                                                    int(spans[s]["end_sp"]), s))
            ordered = [ids[domain, doc, s] for s in span_ids]
            for pos, key in enumerate(ordered):
                local[key] = ordered, pos
                word_count[key] = len(tokens(spans[span_ids[pos]]["text_sp"]))
    assert len(ids) == len(local) == len(word_count) == 35659
    return ids, local, word_count


def expand(centers, offsets, local):
    prefix = []
    for item in centers:
        document, pos = local[item]
        for distance in offsets:
            j = pos + distance
            if 0 <= j < len(document) and document[j] not in prefix:
                prefix.append(document[j])
                if len(prefix) == 10:
                    return prefix
    raise ValueError("fewer than ten distinct output spans")


def predict(index, stream, local, words):
    """Fix all predictions on user turns before accessing reply annotations."""
    decay = np.zeros(index.n, dtype=np.float64)
    decisions = {}
    for i, (is_user, text) in enumerate(stream):
        decay *= 0.5
        decay += index.score(text)
        if not is_user:
            continue
        centers = ranked_centers(decay)
        selected = {name: expand(centers, steps, local) for name, steps in OFFSETS.items()}
        assert selected["B"] == centers[:10]
        limit = sum(words[s] for s in selected["B"])
        capped = {}
        for name, prefix in selected.items():
            accepted = set()
            used = 0
            for s in prefix:
                if used + words[s] <= limit:
                    accepted.add(s)
                    used += words[s]
            assert used <= limit and accepted <= set(prefix)
            capped[name] = accepted
        assert capped["B"] == set(selected["B"])
        decisions[i] = selected, capped
    return decisions


def empty():
    return dict(turns=0, **{budget: Counter(B=0, W=0, F=0, L=0, F_gain_over_W=0, F_loss_to_W=0)
                            for budget in BUDGETS})


def score(domain, turns, decisions, ids, result):
    previous_docs = None
    seen_agent = False
    counts = result["counts"]
    for i, turn in enumerate(turns):
        assert turn["turn_id"] == i + 1
        if turn["role"] == "user":
            continue
        assert turn["role"] == "agent"
        counts["agents"] += 1
        references = {(domain, r["doc_id"], r["id_sp"]) for r in turn["references"]}
        correct = {ids[ref] for ref in references}
        docs = {(d, name) for d, name, _ in references}
        if not seen_agent:
            counts["excluded_first_agent"] += 1
        elif i - 1 not in decisions:
            counts["excluded_not_after_user"] += 1
        elif not correct:
            counts["excluded_empty"] += 1
        else:
            label = ("no_previous_source" if previous_docs is None else
                     "intersect" if docs & previous_docs else "disjoint")
            for target in (result["main"], result[label]):
                target["turns"] += 1
            for field, choices in zip(BUDGETS, decisions[i - 1]):
                hits = {name: int(correct.issubset(items)) for name, items in choices.items()}
                hits["F_gain_over_W"] = int(hits["F"] > hits["W"])
                hits["F_loss_to_W"] = int(hits["F"] < hits["W"])
                result["main"][field].update(hits)
                result[label][field].update(hits)
        if docs:
            previous_docs = docs
        seen_agent = True


def audit(chats, index, ids, local, words):
    counts = Counter(dialogues=0, agents=0, user_prefixes=0, excluded_first_agent=0,
                     excluded_not_after_user=0, excluded_empty=0)
    result = {name: empty() for name in STRATA}
    result["counts"] = counts
    for domain, batch in chats["dial_data"].items():
        for chat in batch:
            turns = chat["turns"]
            counts["dialogues"] += 1
            stream = ((t["role"] == "user", t["utterance"]) for t in turns)
            decisions = predict(index, stream, local, words)
            counts["user_prefixes"] += len(decisions)
            score(domain, turns, decisions, ids, result)
    assert counts["agents"] == (result["main"]["turns"] + counts["excluded_first_agent"]
                                 + counts["excluded_not_after_user"] + counts["excluded_empty"])
    assert result["main"]["turns"] == sum(result[s]["turns"] for s in STRATA[1:])
    for s in STRATA:
        group = result[s]
        for name in OFFSETS:
            assert 0 <= group[BUDGETS[1]][name] <= group[BUDGETS[0]][name] <= group["turns"]
        assert group[BUDGETS[1]]["B"] == group[BUDGETS[0]]["B"]
        for budget in BUDGETS:
            block = group[budget]
            assert block["F"] - block["W"] == block["F_gain_over_W"] - block["F_loss_to_W"]
    for budget in BUDGETS:
        for key, value in result["main"][budget].items():
            assert value == sum(result[s][budget][key] for s in STRATA[1:])
    return result


def run():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    raw = TRAIN.read_bytes()
    if sha256(raw).hexdigest() != TRAIN_SHA256:
        raise ValueError("unexpected official training split")
    train = json.loads(raw)
    del raw
    validation, documents = load(offline=True)
    collection = documents["doc_data"]
    index = Index(collection)
    ids, local, words = ordered_links(index, collection)
    tree = {}
    for split, chats in (("validation", validation), ("train", train)):
        block = audit(chats, index, ids, local, words)
        if split == "validation":
            prior = json.loads((HERE / "neighbors.json").read_bytes())
            for group in STRATA:
                assert block[group]["turns"] == prior[group]["turns"]
                for field in BUDGETS:
                    for method in ("B", "W"):
                        assert block[group][field][method] == prior[group][field][method]["all"]
        tree[split] = block
        print(split, block["main"], flush=True)
    return tree


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = run()
    path = HERE / "direction.json"
    raw = (json.dumps(result, sort_keys=True, indent=2) + "\n").encode()
    if args.write:
        path.write_bytes(raw)
    if path.read_bytes() != raw:
        raise ValueError("Directional audit changed")
    print("PASS direction")
