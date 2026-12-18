"""QuAC v0.2 held-out retrieval diagnostic. Python 3.10+ and NumPy 1.22+."""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import sys
import urllib.request
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
DATA = ROOT / ".cache" / "val_v0.2.json"
URL = "https://s3.amazonaws.com/my89public/quac/val_v0.2.json"
SHA256 = "09e622916280ba04c9352acb1bc5bbe80f11a2598f6f34e934c51d9e6570f378"
PROTOCOL = "14c71bc970b166cc102bf9af27faacc8865dff51c7806f46274bf50928129a26"
NA = "CANNOTANSWER"
K, DEPTH, SEED, REPS = 10, 20, 20261216, 10_000
CENTERS = ("A", "B")
METHODS = ("raw", "W", "F", "L", "F_cap_W")
OFFSETS = ((0,), (0, -1, 1), (0, 1, 2), (0, -1, -2))
PAIRS = ((2, 1), (4, 1), (1, 0), (2, 0), (2, 3))
ABBREVIATIONS = set(("mr mrs ms dr prof sr jr st rev gen lt capt col hon gov sen rep vs etc "
                     "fig no inc co ltd jan feb mar apr may jun jul aug sep oct nov dec").split())
BOUNDARY = re.compile(r"""([.!?])["')\]}’”]*\s+""")
WORD = re.compile("[a-z0-9]+")
PREVIOUS = re.compile(r"([a-zA-Z.]+)$")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load_data(offline=False):
    if not DATA.exists():
        if offline:
            raise FileNotFoundError("Run once without --offline to download the pinned official dev set.")
        with urllib.request.urlopen(URL, timeout=90) as response:
            raw = response.read()
        if sha(raw) != SHA256:
            raise ValueError("Official file digest changed; stop before evaluation.")
        DATA.parent.mkdir(exist_ok=True)
        DATA.write_bytes(raw)
    raw = DATA.read_bytes()
    if sha(raw) != SHA256:
        raise ValueError("Local data digest mismatch; stop before evaluation.")
    return json.loads(raw)["data"]


def body(context):
    return context.rstrip().removesuffix(NA).rstrip()


def words(text):
    return WORD.findall(text.lower())


def split(text, protect):
    """Character spans in the original unshifted paragraph, excluding outer whitespace."""
    start = len(text) - len(text.lstrip())
    for m in BOUNDARY.finditer(text):
        if protect and m[1] == ".":
            prev = PREVIOUS.search(text[:m.start()])
            token = prev[1].lower() if prev else ""
            if (text[m.end():m.end()+1].islower() or token in ABBREVIATIONS
                    or re.fullmatch(r"[a-z](?:\.[a-z])*", token)):
                continue
        end = m.start() + len(m.group().rstrip())
        if end > start:
            yield start, end
        start = m.end()
    end = len(text.rstrip())
    if end > start:
        yield start, end


def top(scores, n=DEPTH):
    """Stable top n, including a deterministic choice at a tied cutoff."""
    x = np.round(scores, 10)
    if len(x) <= n:
        return np.argsort(-x, kind="stable").tolist()
    threshold = np.partition(x, len(x) - n)[-n]
    better = np.flatnonzero(x > threshold)
    ties = np.flatnonzero(x == threshold)
    ordered = better[np.argsort(-x[better], kind="stable")]
    return np.concatenate((ordered, ties[:n-len(ordered)])).tolist()


class Index:
    def __init__(self, paragraphs, protect):
        headings = {}
        for text, title, section, _ in paragraphs:
            headings[text] = min(headings.get(text, (title, section)), (title, section))
        self.docs = sorted(headings, key=lambda doc: (*headings[doc], doc))
        self.locations, self.owner, self.spans, self.cost = {}, [], [], []
        counts = defaultdict(list)
        lengths = []
        for owner, text in enumerate(self.docs):
            heading = " ".join(headings[text]) + " "
            ids = []
            cursor = 0
            for left, right in split(text, protect):
                assert cursor <= left < right <= len(text) and not text[cursor:left].strip()
                cursor = right
                key = len(lengths)
                ids.append(key)
                self.owner.append(owner)
                self.spans.append((left, right))
                sentence = text[left:right]
                self.cost.append(len(words(sentence)))
                tokens = words(heading + sentence)
                lengths.append(len(tokens))
                for term, count in Counter(tokens).items():
                    counts[term].append((key, count))
            assert ids and not text[cursor:].strip()
            self.locations[text] = tuple(ids)
        self.n = len(lengths)
        norm = 1.2 * (.25 + .75 * np.array(lengths, dtype=float) / np.mean(lengths))
        self.postings = {}
        for term, hits in counts.items():
            ids, freq = np.asarray(hits).T
            idf = math.log1p((self.n - len(ids) + .5) / (len(ids) + .5))
            self.postings[term] = ids, idf * (2.2 * freq) / (freq + norm[ids])

    def score(self, utterance):
        result = np.zeros(self.n)
        for term in sorted(set(words(utterance))):
            if term in self.postings:
                ids, weights = self.postings[term]
                result[ids] += weights
        return result

    def rankings(self, questions_and_past):
        # Only question strings and PREVIOUS orig_answer strings enter the ranker.
        memory = np.zeros(self.n)
        for question, previous in questions_and_past:
            if previous is not None:
                memory = self.score(previous) + .5 * memory
            current = self.score(question)
            memory = current + .5 * memory
            yield top(current), top(memory)

    def locate(self, text, ref):
        if ref["text"].strip() == NA:
            return None, "unanswerable"
        start, raw = ref["answer_start"], ref["text"]
        if (not isinstance(start, int) or start < 0 or not raw.strip()
                or text[start:start+len(raw)] != raw):
            return None, "bad_offset"
        lo, hi = start + len(raw) - len(raw.lstrip()), start + len(raw.rstrip())
        group = frozenset(i for i in self.locations[text]
                          if self.spans[i][0] < hi and self.spans[i][1] > lo)
        # Splitting already verified every excluded character is whitespace.
        if not group or self.spans[min(group)][0] > lo or self.spans[max(group)][1] < hi:
            return None, "uncovered"
        return (group, (lo, hi)), "located"

    def windows(self, rank):
        assert len(rank) == len(set(rank)) == DEPTH
        result = []
        for offsets in OFFSETS:
            items = []
            for center in rank:
                for delta in offsets:
                    j = center + delta
                    if 0 <= j < self.n and self.owner[center] == self.owner[j] and j not in items:
                        items.append(j)
                    if len(items) == K:
                        break
                if len(items) == K:
                    break
            assert len(items) == len(set(items)) == K and items[0] == rank[0]
            result.append(items)
        cap = sum(self.cost[i] for i in result[1])
        trimmed = []
        for i in result[2]:
            if self.cost[i] <= cap:
                trimmed.append(i)
                cap -= self.cost[i]
        result.append(trimmed)
        amounts = [sum(self.cost[i] for i in items) for items in result]
        assert amounts[-1] <= amounts[1] and set(trimmed) <= set(result[2])
        assert result[0] == rank[:K]
        return tuple(map(frozenset, result)), amounts


def visible_stream(qas):
    # No answer is requested until the turn's rankings have been returned.
    previous = None
    for qa in qas:
        yield qa["question"], previous
        previous = qa["orig_answer"]["text"]


@dataclass
class Row:
    dialog: int
    turn: int
    boundaries: tuple
    groups: set
    original: frozenset | None
    tags: set
    windows: tuple
    costs: list


def evaluate(paragraphs, protect):
    index = Index(paragraphs, protect)
    stats = Counter(dialogues=len(paragraphs), distinct_paragraphs=len(index.docs),
                    sentences=index.n, unlocatable_noninitial_turns=0, unreachable=0,
                    omitted_no_references=0, unlocated_noninitial_references=0,
                    unlocated_references=0, original_not_in_answers=0)
    stats.update({"distinct_titles": len(set(t for _, t, _, _ in paragraphs))})
    sizes, valid_sizes, rows = Counter(), Counter(), []
    for d, (text, _, _, qas) in enumerate(paragraphs):
        # Finish every ranking before looking up reference positions for this conversation.
        rankings = list(index.rankings(visible_stream(qas)))
        previous = None
        assert rankings[0][0] == rankings[0][1]
        for t, (qa, ranks) in enumerate(zip(qas, rankings, strict=True)):
            stats["turns"] += 1
            refs = qa["answers"]
            sizes[len(refs)] += 1
            locs = []
            na = 0
            for ref in refs:
                loc, state = index.locate(text, ref)
                stats["references"] += 1
                stats["references_" + state] += 1
                stats["noninitial_references_" + state] += int(t > 0)
                if state == "unanswerable":
                    na += 1
                elif loc is not None:
                    locs.append(loc)
                else:
                    stats["unlocated_references"] += 1
                    stats["unlocated_noninitial_references"] += int(t > 0)
            orig, _ = index.locate(text, qa["orig_answer"])
            stats["original_not_in_answers"] += int(qa["orig_answer"] not in refs)
            original = orig[0] if orig else None
            past, previous = previous, original
            if t == 0:
                stats["first_turns"] += 1
                continue
            stats["noninitial_turns"] += 1
            if not refs:
                stats["omitted_no_references"] += 1
                continue
            if na == len(refs):
                stats["all_unanswerable_noninitial"] += 1
                continue
            if not locs:
                stats["unlocatable_noninitial_turns"] += 1
                continue
            stats["included"] += 1
            valid_sizes[len(locs)] += 1
            groups = {loc[0] for loc in locs}
            tags = {"all"}
            if na:
                tags.add("mixed_unanswerable")
            if len(locs) * 2 > len(refs):
                tags.add("majority_located")
            if len(locs) == len(refs) and len(groups) == 1:
                tags.add("unanimous_group")
                if len(refs) == 5:
                    tags.add("five_unanimous_group")
                if len({loc[1] for loc in locs}) == 1:
                    tags.add("unanimous_chars")
            if original:
                tags.add("original_only")
            if min(map(len, groups)) > K:
                stats["unreachable"] += 1
            if min(map(len, groups)) > 1:
                tags.add("all_multi")
            elif max(map(len, groups)) == 1:
                tags.add("all_single")
            else:
                tags.add("mixed_lengths")
            if past is None:
                tags.add("previous_missing")
            elif any(past & group for group in groups):
                tags.add("previous_overlaps")
            else:
                tags.add("previous_disjoint")
            signature = tuple(tuple(index.spans[i] for i in sorted(group)) for group, _ in locs)
            outs, costs = zip(*(index.windows(rank) for rank in ranks))
            rows.append(Row(d, t, signature, groups, original, tags, outs, costs))
    assert stats["turns"] == stats["first_turns"] + stats["noninitial_turns"]
    assert stats["noninitial_turns"] == sum(stats[key] for key in (
        "all_unanswerable_noninitial", "omitted_no_references", "unlocatable_noninitial_turns", "included"))
    assert stats["included"] == len(rows)
    return rows, {**stats, "reference_count_per_turn": dict(sorted(sizes.items())),
                  "located_count_per_included_turn": dict(sorted(valid_sizes.items()))}


def intervals(dialogs, differences, repeats=REPS):
    """Paired ratio estimator. Resample whole included dialogs, not individual turns."""
    unique, ids = np.unique(np.array(dialogs), return_inverse=True)
    u = len(unique)
    ids = ids.ravel()
    compact = np.zeros((u, 1 + differences.shape[1]), dtype=np.int64)
    compact[:, 0] = np.bincount(ids)
    np.add.at(compact[:, 1:], ids, differences)
    assert compact[:, 0].sum() == len(dialogs)
    rng = np.random.Generator(np.random.PCG64(SEED))
    out = np.zeros((repeats, differences.shape[1]))
    for start in range(0, repeats, 256):
        n = min(repeats - start, 256)
        draw = rng.integers(0, u, size=(n, u))
        # Compact each draw to bootstrap frequencies; all contrasts see the same draw.
        freq = np.bincount((draw + u * np.arange(n)[:, None]).ravel(),
                           minlength=n * u).reshape(n, u)
        sums = freq @ compact
        out[start:start+n] = 100 * sums[:, 1:] / sums[:, [0]]
    return np.percentile(out, [2.5, 97.5], axis=0).T


def summarize(rows, tag):
    sample = [r for r in rows if tag in r.tags]
    if not sample:
        return {"n": 0}
    dialogs = [r.dialog for r in sample]
    n = len(sample)
    full = np.zeros((n, 2, len(METHODS)), dtype=np.int8)
    overlap = np.zeros_like(full)
    counts = np.zeros_like(full)
    for i, row in enumerate(sample):
        gold = {row.original} if tag == "original_only" else row.groups
        assert all(gold)
        union = set().union(*gold)
        for j, windows in enumerate(row.windows):
            for m, hits in enumerate(windows):
                full[i,j,m] = any(group <= hits for group in gold)
                overlap[i,j,m] = bool(hits & union)
                counts[i,j,m] = len(hits)
    costs = np.array([r.costs for r in sample])
    assert (full <= overlap).all() and (full[:,:,4] <= full[:,:,2]).all()
    assert (costs[:,:,4] <= costs[:,:,1]).all() and (counts[:,:,:4] == K).all()
    diffs = np.column_stack([full[:,j,a] - full[:,j,b]
                             for j in range(2) for a,b in PAIRS])
    ci = intervals(dialogs, diffs)
    result = {"n": n, "dialogues": len(set(dialogs))}
    for j, center in enumerate(CENTERS):
        metrics = {}
        for m, method in enumerate(METHODS):
            hits = int(full[:,j,m].sum())
            metrics[method] = {
                "complete": hits, "complete_pct": round(hits * 100 / n, 6),
                "any": int(overlap[:,j,m].sum()),
                "mean_body_words": round(float(costs[:,j,m].mean()), 6),
                "mean_sentences": round(float(counts[:,j,m].mean()), 6)}
        contrasts = {}
        for k, (a,b) in enumerate(PAIRS):
            slot = j * len(PAIRS) + k
            wins = int((diffs[:,slot] > 0).sum())
            losses = int((diffs[:,slot] < 0).sum())
            net = wins - losses
            assert net == metrics[METHODS[a]]["complete"] - metrics[METHODS[b]]["complete"]
            contrasts[METHODS[a] + "_minus_" + METHODS[b]] = {
                "win": wins, "loss": losses, "net": net,
                "difference_pp": round(100 * net / n, 6),
                "ci95_pp": ci[slot].round(6).tolist()}
        result[center] = {"metrics": metrics, "contrasts": contrasts,
                          "removed_at_least_one": int((counts[:,j,4] < K).sum()),
                          "max_cap_excess_words": int(np.max(costs[:,j,4] - costs[:,j,1]))}
    return result


def run(offline):
    if not __debug__:
        raise RuntimeError("Do not disable validation assertions.")
    protocol = (ROOT / "PROTOCOL.md").read_bytes().replace(b"\r\n", b"\n")
    if sha(protocol) != PROTOCOL:
        raise ValueError("Frozen protocol checksum mismatch.")
    data = load_data(offline)
    paragraphs = [(body(p["context"]), a["title"], a["section_title"], p["qas"])
                  for a in data for p in a["paragraphs"]]
    assert all(p["context"].rstrip().endswith(NA) for a in data for p in a["paragraphs"])
    assert len(paragraphs) == 1000 and sum(len(p[3]) for p in paragraphs) == 7354
    study = {"data_url": URL, "data_sha256": SHA256, "protocol_sha256_lf": PROTOCOL,
             "script_sha256_lf": sha(Path(__file__).read_bytes().replace(b"\r\n", b"\n")),
             "python": sys.version.split()[0], "numpy": np.__version__,
             "seed": SEED, "bootstraps": REPS, "k": K, "center_depth": DEPTH}
    results = {}
    for label, protect in [("punctuation", False), ("protected", True)]:
        rows, totals = evaluate(paragraphs, protect)
        print(label, totals, flush=True)
        results[label] = rows
        study[label] = {"selection": totals, "subsets": {}}
    for a, b in zip(*results.values(), strict=True):
        assert (a.dialog, a.turn) == (b.dialog, b.turn)
        if a.boundaries == b.boundaries:
            a.tags.add("same_boundaries")
            b.tags.add("same_boundaries")
    tags = sorted({tag for rows in results.values() for row in rows for tag in row.tags})
    for label, rows in results.items():
        for tag in tags:
            summary = summarize(rows, tag)
            study[label]["subsets"][tag] = summary
            if tag == "all":
                print(label, summary["B"]["contrasts"], flush=True)
    return study


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Do not download if the data cache is absent.")
    parser.add_argument("--check", action="store_true", help="Repeat and compare without overwriting results.")
    args = parser.parse_args()
    study = run(args.offline)
    path = ROOT / "results.json"
    out = json.dumps(study, ensure_ascii=False, indent=2) + "\n"
    if args.check:
        if path.read_text(encoding="utf-8") != out:
            raise AssertionError("Results, code or runtime changed.")
        print("Aggregate results exactly reproduced.")
    else:
        path.write_text(out, encoding="utf-8", newline="\n")
        print(path)


if __name__ == "__main__":
    main()
