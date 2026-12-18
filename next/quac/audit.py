"""Independent reconstruction of the two main contrasts, plus post hoc history ablations."""
from collections import Counter, defaultdict
import argparse
import hashlib
import json
import math
import re
from pathlib import Path

import numpy as np

from run import load_data, ROOT

STRATEGIES = ("A", "B", "Q", "P")
PAIRS = (("B", "A"), ("B", "Q"), ("P", "A"), ("B", "P"))
PROTECTED = ("mr mrs ms dr prof sr jr st rev gen lt capt col hon gov sen rep vs etc "
             "fig no inc co ltd jan feb mar apr may jun jul aug sep oct nov dec").split()


def chunks(text, protected):
    """Independent splitter scans gaps instead of searching for sentence terminators."""
    cursor = len(text) - len(text.lstrip())
    for gap in re.finditer(r"\s+", text):
        before = text[:gap.start()].rstrip("\"')]}’”")
        if not before.endswith((".", "!", "?")):
            continue
        if protected and before.endswith("."):
            matched = re.search(r"[A-Za-z.]+\Z", before[:-1])
            abbreviation = matched.group(0).lower() if matched else ""
            if abbreviation in PROTECTED or (abbreviation and all(
                    len(piece) == 1 for piece in abbreviation.split("."))):
                continue
            if text[gap.end():gap.end()+1].islower():
                continue
        yield cursor, gap.start()
        cursor = gap.end()
    if text[cursor:].strip():
        yield cursor, len(text.rstrip())


def tokenize(text):
    return re.findall("[a-z0-9]+", text.lower())


def make_index(documents, protected):
    positions, ids, costs, lengths = [], {}, [], []
    posting = defaultdict(dict)
    for title, section, doc in documents:
        charmap = np.full(len(doc), -1, dtype=np.int32)
        sentence_ids = []
        for j, (start, end) in enumerate(chunks(doc, protected)):
            sid = len(positions)
            sentence_ids.append(sid)
            positions.append((sentence_ids, j))
            charmap[start:end] = sid
            tokens = tokenize(doc[start:end])
            costs.append(len(tokens))
            tokens += tokenize(title) + tokenize(section)
            lengths.append(len(tokens))
            for term, tf in Counter(tokens).items():
                posting[term][sid] = tf
        ids[doc] = charmap
    size = len(positions)
    avg = sum(lengths) / size
    weights = {}
    for term, docfreq in posting.items():
        idf = math.log(1 + (size - len(docfreq) + .5) / (len(docfreq) + .5))
        values = [idf * tf * 2.2 / (tf + 1.2 * (1 - .75 + .75 * lengths[i] / avg))
                  for i, tf in docfreq.items()]
        weights[term] = np.array(list(docfreq)), np.array(values)

    def score(text):
        s = np.zeros(size)
        for term in sorted(set(tokenize(text))):
            if term in weights:
                key, value = weights[term]
                s[key] += value
        return s
    return positions, ids, costs, score


def outputs(positions, costs, score):
    # Stable full sort. Generate in local paragraph coordinates, then deduplicate.
    centers = np.round(-score, 10).argsort(kind="stable")[:20]
    def neighborhood(order):
        proposal = {}
        for center in centers:
            seq, start = positions[center]
            for off in order:
                if 0 <= start + off < len(seq):
                    proposal[seq[start + off]] = None
        out = list(proposal)[:10]
        assert len(out) == 10
        return out
    w = neighborhood([0, -1, 1])
    f = neighborhood([0, 1, 2])
    limit = sum(costs[k] for k in w)
    cap = []
    for k in f:
        if sum(costs[j] for j in cap) + costs[k] <= limit:
            cap.append(k)
    assert sum(costs[j] for j in cap) <= limit
    return w, f, cap


def paired_ci(keys, values):
    # Direct indexing, no histogram or matrix product from main script.
    ordered = sorted(set(keys))
    counts = Counter(keys)
    acc = defaultdict(lambda: np.zeros(values.shape[1], dtype=np.int64))
    for key, row in zip(keys, values, strict=True):
        acc[key] += row
    sizes = np.array([counts[k] for k in ordered])
    numerators = np.array([acc[k] for k in ordered])
    rng = np.random.Generator(np.random.PCG64(20261216))
    distribution = []
    for _ in range(100):
        take = rng.integers(len(ordered), size=(100, len(ordered)))
        numer = numerators[take].sum(axis=1)
        denom = sizes[take].sum(axis=1)
        distribution.append(100 * numer / denom[:, None])
    return np.quantile(np.vstack(distribution), [.025, .975], axis=0).T.round(6)


def audit(data, target, protected):
    dialogs = [(a["title"], a["section_title"], p["context"].rstrip()[:-len("CANNOTANSWER")].rstrip(),
                p["qas"]) for a in data for p in a["paragraphs"]]
    documents = sorted(set((t, s, text) for t,s,text,_ in dialogs))
    assert len(documents) == len({p[2] for p in dialogs}) == 1000
    positions, ids, costs, score = make_index(documents, protected)
    assert len(positions) == target["selection"]["sentences"]
    hits, words, groups, articles = [], [], [], []
    for d, (title, _, doc, qas) in enumerate(dialogs):
        earlier = []
        for t, qa in enumerate(qas):
            current = score(qa["question"])
            if t:
                # Rebuild each history by direct powers of two over all past utterances.
                b = current.copy()
                q = current.copy()
                p = current + .5 * earlier[-1]
                for index, old in enumerate(reversed(earlier), 1):
                    b += 2. ** (-index) * old
                    if index % 2 == 0:
                        q += 2. ** (-index) * old
                predicted = [outputs(positions, costs, scores) for scores in (current,b,q,p)]
                gold = []
                for ref in qa["answers"]:
                    if ref["text"] == "CANNOTANSWER":
                        continue
                    i = ref["answer_start"]
                    j = i + len(ref["text"])
                    assert doc[i:j] == ref["text"]
                    required = set(ids[doc][i:j]) - {-1}
                    assert required
                    gold.append(required)
                if gold:
                    hits.append([[any(g.issubset(o) for g in gold) for o in methods]
                                 for methods in predicted])
                    words.append([[sum(costs[s] for s in o) for o in methods]
                                  for methods in predicted])
                    groups.append(d)
                    articles.append(title)
            earlier.extend((current, score(qa["orig_answer"]["text"])))
    n = len(hits)
    target = target["subsets"]["all"]
    assert n == target["n"] and len(set(groups)) == target["dialogues"]
    hits = np.array(hits, dtype=np.int16)
    words = np.array(words, dtype=np.int64)
    assert (words[:,:,2] <= words[:,:,0]).all()
    methods = ("W", "F", "F_cap_W")
    totals = {}
    vectors = {}
    for i, strategy in enumerate(STRATEGIES):
        totals[strategy] = {}
        for j, method in enumerate(methods):
            metric = {"complete": int(hits[:,i,j].sum()),
                      "mean_body_words": round(float(words[:,i,j].mean()), 6)}
            totals[strategy][method] = metric
            if strategy in ("A","B"):
                assert all(target[strategy]["metrics"][method][k] == value
                           for k, value in metric.items())
        for j in (1,2):
            vectors[strategy + "." + methods[j] + "_minus_W"] = hits[:,i,j] - hits[:,i,0]
    for left, right in PAIRS:
        for method in methods[1:]:
            suffix = "." + method + "_minus_W"
            vectors[left + "_vs_" + right + suffix] = vectors[left + suffix] - vectors[right + suffix]
    contrasts = np.column_stack(list(vectors.values()))
    intervals = paired_ci(groups, contrasts)
    by_title = paired_ci(articles, contrasts)
    results = {}
    for k, (name, vec) in enumerate(vectors.items()):
        outcome = {"net": int(vec.sum()), "difference_pp": round(100 * int(vec.sum()) / n, 6),
                   "ci95_dialogue_pp": intervals[k].tolist(), "ci95_title_pp": by_title[k].tolist()}
        center, method = name.split(".")
        if center in STRATEGIES:
            outcome["win"] = int((vec > 0).sum())
            outcome["loss"] = int((vec < 0).sum())
            if center in ("A", "B"):
                stored = target[center]["contrasts"][method]
                assert all(outcome[key] == stored[key] for key in ("net","difference_pp","win","loss"))
                assert outcome["ci95_dialogue_pp"] == stored["ci95_pp"]
        results[name] = outcome
    return {"n": n, "dialogues": len(set(groups)), "title_clusters": len(set(articles)),
            "independent_A_B_reconstruction": "passed", "totals": totals, "contrasts": results}


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = load_data(offline=True)
    result_bytes = (ROOT / "results.json").read_bytes().replace(b"\r\n", b"\n")
    stored = json.loads(result_bytes)
    out = {"main_json_sha256_lf": hashlib.sha256(result_bytes).hexdigest(),
           "audit_script_sha256_lf": hashlib.sha256(Path(__file__).read_bytes().replace(b"\r\n",b"\n")).hexdigest(),
           "purpose": "Post hoc component checks and independent implementation for registered main contrasts"}
    for name, protect in (("punctuation", False), ("protected", True)):
        out[name] = audit(data, stored[name], protect)
        print(name, "passed", out[name]["contrasts"]["B_vs_A.F_minus_W"], flush=True)
    path = ROOT / "audit.json"
    encoded = json.dumps(out, ensure_ascii=False, indent=2) + "\n"
    if args.check:
        assert path.read_text(encoding="utf-8") == encoded
        print("Audit reproduced.")
    else:
        path.write_text(encoded, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
