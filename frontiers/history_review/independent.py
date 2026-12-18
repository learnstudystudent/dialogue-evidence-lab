"""Independent offline top-10 audit of visible MultiDoc2Dial dialogue prefixes.

Imports only the raw-data loader from the experiment. No ranking, user text,
document text, reference, query ID or individual prediction is persisted.
"""
from collections import Counter, defaultdict
import argparse
import json
from math import log1p
from pathlib import Path
import re
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "dialogue_history"))
from source import load


TOKEN = re.compile("[a-z0-9]+")


def tokens(text):
    return TOKEN.findall(text.lower())


class Index:
    """Global inverted index with one immutable BM25 posting list per term."""

    def __init__(self, domains):
        self.keys = sorted((domain, document, span)
                           for domain, docs in domains.items()
                           for document, obj in docs.items()
                           for span in obj["spans"])
        self.n = len(self.keys)
        lengths = np.zeros(self.n, dtype=np.float64)
        postings = defaultdict(list)
        for i, (domain, document, span) in enumerate(self.keys):
            obj = domains[domain][document]
            words = tokens(obj["title"] + " " + obj["spans"][span]["text_sp"])
            lengths[i] = len(words)
            for word, count in Counter(words).items():
                postings[word].append((i, count))
        normalizer = 1.2 * (0.25 + 0.75 * lengths / lengths.mean())
        self.weight = {}
        for word, rows in postings.items():
            idx, counts = np.asarray(rows, dtype=np.int64).T
            freq = counts.astype(np.float64)
            df = len(idx)
            idf = log1p((self.n - df + 0.5) / (df + 0.5))
            self.weight[word] = (idx, idf * 2.2 * freq / (freq + normalizer[idx]))

    def score(self, visible_text):
        result = np.zeros(self.n, dtype=np.float64)
        for term in sorted(set(tokens(visible_text))):
            if term in self.weight:
                idx, weight = self.weight[term]
                result[idx] += weight
        return result


def ten(scores):
    """Only membership matters. Resolve every rounding tie by global key order."""
    edge = float(np.partition(scores, -10)[-10])
    # Beyond two decimal quanta no value can tie with the rounded tenth.
    above = np.flatnonzero(scores > edge + 2e-10)
    close = np.flatnonzero(np.abs(scores - edge) <= 2.01e-10)
    # Group by rounded score. Traversing indices in ascending order implements
    # the lexicographic tie break, even for all-zero ranking vectors.
    near = sorted((int(i) for i in close if scores[i] <= edge + 2e-10),
                  key=lambda i: -round(float(scores[i]), 10))
    selected = frozenset(map(int, above)) | frozenset(near[:10 - len(above)])
    if len(selected) != 10:
        raise ArithmeticError("incomplete prefix")
    return selected


def predict(index, utterances):
    """Only consume past and current text. Emit at ALL user turns before next()."""
    decay = np.zeros(index.n, dtype=np.float64)
    full = np.zeros(index.n, dtype=np.float64)
    predictions = {}
    for i, (is_user, text) in enumerate(utterances):
        current = index.score(text)
        decay *= 0.5
        decay += current
        full += current
        if is_user:
            predictions[i] = (ten(current), ten(decay), ten(full))
    return predictions


def count_row(row, truth, outputs):
    row["turns"] += 1
    exact = [truth <= selected for selected in outputs]
    for tag, x, found in zip(("A", "B", "H"), outputs, exact):
        row[tag + "_all"] += int(found)
        row[tag + "_any"] += int(not truth.isdisjoint(x))
    row["B_gain_over_A"] += int(exact[1] and not exact[0])
    row["B_loss_to_A"] += int(exact[0] and not exact[1])


def empty_row():
    return Counter({k: 0 for k in ("turns", "A_all", "A_any", "B_all", "B_any", "H_all",
                                   "H_any", "B_gain_over_A", "B_loss_to_A")})


def grade(domain, turns, predictions, ids, rows, counts):
    """Ground truth becomes available only here, after ALL outputs are frozen."""
    previous = None
    seen_agent = False
    for i, t in enumerate(turns):
        if t["turn_id"] != i + 1:
            raise ValueError("out of order")
        if t["role"] != "agent":
            if t["role"] != "user":
                raise ValueError("unrecognized role")
            continue
        counts["agents"] += 1
        refs = {(domain, r["doc_id"], r["id_sp"]) for r in t["references"]}
        if not refs <= ids.keys():
            raise ValueError("unknown span")
        docs = {(d, doc) for d, doc, _ in refs}
        truth = {ids[key] for key in refs}
        if not seen_agent:
            counts["excluded_first_agent"] += 1
        elif i - 1 not in predictions:
            counts["excluded_not_after_user"] += 1
        elif not truth:
            counts["excluded_empty"] += 1
        else:
            outputs = predictions[i - 1]
            stratum = ("no_previous_source" if previous is None else
                       "disjoint" if docs.isdisjoint(previous) else "intersect")
            count_row(rows["main"], truth, outputs)
            count_row(rows[stratum], truth, outputs)
            if 2 <= len(truth) <= 10:
                count_row(rows["two_to_ten"], truth, outputs)
            if len(truth) > 10:
                counts["over_ten"] += 1
        if docs:
            previous = docs
        seen_agent = True


def audit():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    dialogues, documents = load(offline=True)
    collection = documents["doc_data"]
    index = Index(collection)
    ids = {key: i for i, key in enumerate(index.keys)}
    assert index.n == len(ids) == 35659
    counts = Counter(documents=sum(len(d) for d in collection.values()), spans=index.n,
                     excluded_empty=0, excluded_not_after_user=0, excluded_first_agent=0,
                     over_ten=0)
    labels = ("main", "intersect", "disjoint", "no_previous_source", "two_to_ten")
    rows = {name: empty_row() for name in labels}
    for domain, group in dialogues["dial_data"].items():
        for dial in group:
            counts["dialogues"] += 1
            turns = dial["turns"]
            visible = ((t["role"] == "user", t["utterance"]) for t in turns)
            predictions = predict(index, visible)
            counts["user_prefixes"] += len(predictions)
            grade(domain, turns, predictions, ids, rows, counts)
    assert counts["dialogues"] == 661
    assert counts["agents"] == (rows["main"]["turns"] + counts["excluded_first_agent"]
                                 + counts["excluded_not_after_user"] + counts["excluded_empty"])
    for name, r in rows.items():
        assert r["B_all"] - r["A_all"] == r["B_gain_over_A"] - r["B_loss_to_A"]
        for tag in ("A", "B", "H"):
            assert 0 <= r[tag + "_all"] <= r[tag + "_any"] <= r["turns"]
    for key, value in rows["main"].items():
        assert value == sum(rows[z][key] for z in ("intersect", "disjoint", "no_previous_source"))
    return {"counts": counts, "at10": rows}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true")
    args = cli.parse_args()
    result = audit()
    path = HERE / "checks.json"
    raw = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    if args.write:
        path.write_bytes(raw)
    if path.read_bytes() != raw:
        raise ValueError("Independent counts changed")
    print("PASS", dict(result["at10"]["main"]))
