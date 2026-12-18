"""Second implementation of cohort filters, postings BM25 and coverage. Offline only."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from math import log1p
from pathlib import Path
import re
import tarfile

ROOT = Path(__file__).resolve().parent


def read():
    path = ROOT / ".cache" / "qasper-train-dev-v0.3.tgz"
    with tarfile.open(path, "r:gz") as tf:
        data = tf.extractfile("qasper-dev-v0.3.json").read()
    if sha256(data).hexdigest() != "2ae7ee62a65b1c4225791c70de80c2aad4e8998cf1fd4f09a53103db4f21af93":
        raise ValueError("unexpected dev data")
    return json.loads(data)


def scan(doc, q, texts):
    excluded = {doc["title"], doc["abstract"]}
    excluded.update(s["section_name"] for s in doc["full_text"])
    excluded.update(c["caption"] for c in doc["figures_and_tables"])
    def clean(s):
        return " ".join(s.casefold().split())
    groups = []
    for ann in q["answers"]:
        a = ann["answer"]
        if a["unanswerable"] or not a["evidence"]:
            continue
        options = []
        if a["yes_no"] is not None:
            options.append(a["yes_no"])
        if clean(a["free_form_answer"]):
            options.append(clean(a["free_form_answer"]))
        if len(a["extractive_spans"]) and all(map(clean, a["extractive_spans"])):
            options.append(tuple(map(clean, a["extractive_spans"])))
        if len(options) != 1:
            continue
        items = set(a["evidence"])
        if items & excluded or any(t.startswith("FLOAT SELECTED") or texts.count(t) != 1 for t in items):
            continue
        groups.append((options[0], frozenset(texts.index(t) for t in items), ann["worker_id"]))
    by_answer = defaultdict(list)
    for sig, group, _ in groups:
        by_answer[sig].append(group)
    if len(groups) == len(q["answers"]) and groups:
        family = [group for _, group, _ in groups]
        yield ("strict" if len(by_answer) == 1 else "mixed"), family
        if len(by_answer) == 1 and len(set(w for _, _, w in groups)) > 1:
            yield "strict_multi", family
    for family in by_answer.values():
        yield "legal_signature", family


def tokens(text):
    return re.findall(r"[a-z0-9]+", text.lower())


def rank(texts, question):
    n = len(texts)
    lengths = [len(tokens(t)) for t in texts]
    words = set(tokens(question))
    postings = defaultdict(dict)
    for i, paragraph in enumerate(texts):
        for t, f in Counter(tokens(paragraph)).items():
            if t in words:
                postings[t][i] = f
    score = [0.0] * n
    for t, docs in sorted(postings.items()):
        df = len(docs)
        weight = log1p((n + 0.5 - df) / (df + 0.5))
        for i, f in docs.items():
            score[i] += weight * (2.2 / (1 + (0.3 + 0.9 * n * lengths[i] / sum(lengths)) / f))
    order = sorted(range(n), key=lambda i: round(score[i], 10), reverse=True)
    return lengths, order


def prefixes(order, sections, within, k):
    for name, delta in (("B", [0]), ("F", [0, 1, 2]), ("L", [0, -1, -2]), ("W", [0, -1, 1])):
        items = dict.fromkeys(i + d for i in order for d in delta if 0 <= i + d < len(order)
                              and (not within or sections[i] == sections[i + d]))
        yield name, set(list(items)[:k])


def main():
    target = json.loads((ROOT / "results.json").read_bytes())["cohorts"]
    stats = defaultdict(Counter)
    metrics = defaultdict(Counter)
    for paper in read().values():
        positions = [(idx, t) for idx, sec in enumerate(paper["full_text"])
                     for t in sec["paragraphs"] if t.strip()]
        sections, texts = zip(*positions)
        for q in paper["qas"]:
            lengths, order = rank(texts, q["question"])
            for cohort, groups in scan(paper, q, texts):
                union = frozenset.union(*groups)
                common = frozenset.intersection(*groups)
                singletons = {next(iter(g)) for g in groups if len(g) == 1}
                principal = common in groups
                n = len(union)
                strata = ["all", "n=" + str(n)] + ["n>=" + str(m) for m in (2, 3) if n >= m]
                for s in strata:
                    stats[cohort, s].update(units=1, annotations=len(groups), observed_C_zero=not principal,
                                            observed_C_exact=n < 3 or principal,
                                            observed_M_exact=n < 3 or len(union - common) <= 1,
                                            observed_P_exact=n < 3 or len(union - singletons) <= 1)
                for k in (5, 10):
                    for within in range(1 + (cohort == "strict")):
                        case = ("section" if within else "paper") + "_k" + str(k)
                        for m, x in prefixes(order, sections, within, k):
                            for s in strata:
                                current = metrics[cohort, s, case]
                                current[m + "_tokens"] += sum(lengths[j] for j in x)
                                current[m + "_G"] += any(g <= x for g in groups)
                                current[m + "_ALL"] += union <= x
                                current[m + "_ANY"] += bool(union & x)
    checked = 0
    for cohort, body in target.items():
        for s in body["strata"]:
            entries = [(stats[cohort, s], body["strata"][s], 6)]
            entries.extend((metrics[cohort, s, t], v[s]["counts"], 16)
                           for t, v in body["retrieval"].items())
            for actual, published, size in entries:
                if len(actual) != size:
                    raise ValueError((cohort, s, "missing verification"))
                for key, count in actual.items():
                    if count != published[key]:
                        raise ValueError((cohort, s, key, count, published[key]))
                    checked += 1
    print("PASS independent filters, alternate BM25 and group coverage:", checked, "aggregate entries")


if __name__ == "__main__":
    main()
