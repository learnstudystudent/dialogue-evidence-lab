"""Independent replay from local public MultiDoc2Dial v1.0. No downloads or project imports."""
from collections import Counter, defaultdict
import argparse
from hashlib import sha256
import json
from math import log1p
from pathlib import Path
import re
import numpy as np

ROOT = Path(__file__).resolve().parent
DEC = ROOT.parent / "decision"
CACHE = DEC / ".cache"
SRC = ROOT.parents[1] / "frontiers" / "dialogue_history" / ".cache"
DIGEST = {
    "doc": "7205be05b7c260fd3c0eda4d98a4abddf7af66c364238f1be509aa139414012d",
    "dial_train": "c9a6ef2e0be22306429e0affa51c2ca164b2808a89a999e7756700170ed15d96",
    "dial_validation": "ce063938b53d96f6128275d76c0ba967a435e3d865d011aaeb6461c2538b2ce4",
}
WORD = re.compile("[a-z0-9]+")


def require(ok, label):
    if not ok:
        raise ValueError(label)


def source(key):
    name = "multidoc2dial_" + key + ".json"
    path = next((base / name for base in (SRC, CACHE) if (base / name).is_file()), None)
    if not path:
        raise FileNotFoundError(name)
    data = path.read_bytes()
    require(sha256(data).hexdigest() == DIGEST[key], "source checksum")
    return json.loads(data)["doc_data" if key == "doc" else "dial_data"]


def token(text):
    return WORD.findall(text.lower())


def identity(text):
    return sha256(" ".join(text.casefold().split()).encode()).digest()


class BodyIndex:
    def __init__(self, docs, names):
        rows, terms, doclen = [], defaultdict(list), []
        self.inner = {}
        self.doc_content = {}
        self.body_content = {}
        self.words = []
        self.doc = []
        self.position = []
        self.domain = []
        self.doc_keys = {}
        for f, name in enumerate(names):
            for key, doc in sorted(docs[name].items()):
                spans = sorted(doc["spans"].items(), key=lambda p: (int(p[1]["start_sp"]),
                                                                      int(p[1]["end_sp"]), p[0]))
                title = token(doc["title"])
                idx = len(self.doc_keys)
                self.doc_keys[name, key] = idx
                self.doc_content[idx] = identity(doc["doc_text"])
                for j, (sid, row) in enumerate(spans):
                    i = len(rows)
                    self.inner[name, key, sid] = i
                    rows.append((name, key, sid))
                    body = token(row["text_sp"])
                    self.body_content[i] = identity(row["text_sp"])
                    self.words.append(len(body))
                    self.doc.append(idx)
                    self.position.append(j)
                    self.domain.append(f)
                    doclen.append(len(body) + len(title))
                    for t, num in Counter(title + body).items():
                        terms[t].append((i, num))
        self.n = len(rows)
        self.words = np.asarray(self.words)
        self.position = np.asarray(self.position)
        self.doc = np.asarray(self.doc)
        self.domain = np.asarray(self.domain)
        self.sizes = np.bincount(self.doc)
        self.tiebreak = np.array(sorted(range(self.n), key=lambda i: rows[i])).argsort()
        self.offsets = np.insert(self.sizes.cumsum(), 0, 0)
        avg = sum(doclen) / len(doclen)
        denom = 1.2 * (.25 + .75 * np.asarray(doclen) / avg)
        self.post = {}
        for term, counts in terms.items():
            ids, tf = np.asarray(counts).T
            idf = log1p((self.n + .5 - len(ids)) / (.5 + len(ids)))
            self.post[term] = ids, idf * 2.2 * tf / (tf + denom[ids])

    def score(self, text):
        values = np.zeros(self.n)
        words = token(text)
        for t in sorted(set(words)):
            if t in self.post:
                ids, score = self.post[t]
                values[ids] += score
        return values, len(words)

    def order(self, a):
        cut = np.partition(a, self.n - 20)[self.n - 20]
        near = np.flatnonzero(a >= cut - 1e-9)
        ordered = sorted(near, key=lambda j: (-round(float(a[j]), 10), self.tiebreak[j]))
        return np.array(ordered[:20])

    def feature_table(self, p, levels, top, turn, user_len, agent_len):
        gaps = np.insert((np.diff(p) != 1) | (np.diff(self.doc[p]) != 0), 0, True)
        start_of_stretch = np.maximum.accumulate(np.where(gaps, np.arange(len(p)), 0))
        run = np.minimum(3, np.arange(len(p)) - start_of_stretch + 1)
        end = np.repeat(np.arange(len(p)), run)
        width = np.nonzero(run[:, None] > np.arange(3))[1] + 1
        start = end + 1 - width
        left = p[start]
        right = p[end]
        doc = self.doc[right]
        size = self.sizes[doc]
        pos = self.position[left]
        last = self.position[right]
        def tot(values):
            return values[left] + np.where(width > 1, values[right], 0) + np.where(
                width > 2, values[(left + right) // 2], 0)
        fields = [width, pos, size - 1 - last, pos / size, size, self.words[left], self.words[right],
                  tot(self.words), np.repeat(turn, len(end)), np.repeat(user_len, len(end)),
                  np.repeat(agent_len, len(end))]
        unique, inverse = np.unique(doc, return_inverse=True)
        for s, rank in zip(levels, top):
            glob = s[rank[0]]
            scale = max(1e-9, glob)
            peak_rel = np.array([s[self.offsets[d]:self.offsets[d + 1]].argmax() for d in unique])[inverse]
            peak = s[self.offsets[doc] + peak_rel]
            rank_vec = np.full(len(p), 21)
            hits = np.searchsorted(p, rank)
            ok = (hits < len(p)) & (p[np.minimum(hits, len(p) - 1)] == rank)
            rank_vec[hits[ok]] = np.arange(1, 21)[ok]
            best = np.maximum.reduce([s[left], s[right], s[(left + right) // 2]])
            near = np.minimum.reduce([rank_vec[start], rank_vec[end], rank_vec[(start + end) // 2]])
            fields.extend((s[left], s[right], best, tot(s) / width, best / scale, near, peak, peak / scale,
                           pos - peak_rel, last - peak_rel, peak - best,
                           np.repeat(glob - s[rank[1]], len(left)), np.repeat(glob, len(left))))
            for j in (left - 2, left - 1, right + 1, right + 2):
                ptr = np.clip(j, 0, self.n - 1)
                fields.append(np.where((j == ptr) & (self.doc[ptr] == doc), s[ptr] / scale, -1.0))
        x = np.column_stack(fields).astype(np.float32)
        return run, start, end, x

    def derive(self, levels, turn, user_len, agent_len):
        top = [self.order(v) for v in levels]
        anchors = np.concatenate([t[:k] for t, k in zip(top, (5, 10, 5, 3))])
        candidates = (anchors[:, None] + np.arange(-2, 7)).clip(0, self.n - 1)
        p = np.unique(candidates[self.doc[candidates] == self.doc[anchors, None]])
        return p, top, self.feature_table(p, levels, top, turn, user_len, agent_len)

    def baseline(self, top):
        ranks = []
        for t, offsets in [(1, (0,)), (1, (0, -1, 1)), (1, (0, 1, 2)), (1, (0, -1, -2)),
                           (1, range(10)), (1, range(5)), (2, range(3)), (2, range(10))]:
            values = [int(x + shift) for x in top[t] for shift in offsets
                      if 0 <= x + shift < self.n and self.doc[x] == self.doc[x + shift]]
            ranks.append(list(dict.fromkeys(values))[:10])
        cap = sum(self.words[ranks[2]])
        def fit(rows):
            out, price = [], 0
            for k in rows:
                if price + self.words[k] <= cap:
                    price += self.words[k]
                    out.append(k)
            return out
        return cap, ranks + list(map(fit, ranks))


def check_features(actual, saved):
    require(actual.shape == saved.shape, "feature shape")
    if not np.array_equal(actual, saved):
        # Direct segment sum and cumulative subtraction can differ by rounding.
        close = np.isclose(actual, saved, rtol=2e-6, atol=2e-6)
        if not close.all():
            raise ValueError(("feature disagreement columns", np.flatnonzero(~close.all(axis=0)).tolist()))
        return int(np.count_nonzero(actual != saved))
    return 0


def prefix_hash(turns):
    h = sha256()
    for t in turns:
        h.update(t["role"].encode())
        h.update(identity(t["utterance"]))
    return h.digest()


def fold_review(index, talks, name, f, train, previous, catalog):
    rng = np.random.Generator(np.random.PCG64(20261216 + f))
    split = "train" if train else "validation"
    with np.load(CACHE / f"{split}_{f}.npz", allow_pickle=False) as z:
        cached = {key: z[key] for key in z.files}
    tot = Counter()
    gp = ip = row = 0
    docs_seen = set()
    fold_gold_rows = []
    selected_by_domain = np.zeros((2, 4), dtype=np.int64)
    for local_chat, talk in enumerate(talks[name]):
        catalog["chat_ids"].add(talk["dial_id"])
        catalog["chats"].add(prefix_hash(talk["turns"]))
        last_docs = None
        b = np.zeros(index.n)
        h = np.zeros(index.n)
        agent = None
        full_prefix = sha256()
        current = None
        turns = talk["turns"]
        for i, t in enumerate(turns):
            a, length = index.score(t["utterance"])
            b = (b / 2) + a
            h = h + a
            if t["role"] == "user":
                current = (a, length, b, h, i + 1)
                text_key = identity(t["utterance"])
                full_prefix.update(t["role"].encode())
                full_prefix.update(text_key)
                continue
            require(t["role"] == "agent", "role")
            docs = {index.doc_keys[name, r["doc_id"]] for r in t["references"]}
            if current is not None and agent is not None and docs:
                # The estimator inputs use only the last completed agent and the user prefix.
                # Gold is applied to the derived pool afterward.
                user, ulen, prev_b, prev_h, turn = current
                p, top, (run, start, end, x) = index.derive(
                    (user, prev_b, agent[0], prev_h), turn, ulen, agent[1])
                gold = {index.inner[name, r["doc_id"], r["id_sp"]] for r in t["references"]}
                members = np.isin(p, list(gold))
                labels = ((end - start + 1 == len(gold)) &
                          members[start] & members[end] & members[(start + end) // 2])
                spans = start == end
                require(int(spans.sum()) == len(p), "all singleton rows")
                tot["questions"] += 1
                tot["group_candidates"] += len(labels)
                tot["item_candidates"] += len(p)
                tot["group_positive"] += int(labels.sum())
                tot["item_positive"] += int(members.sum())
                docs_seen |= docs
                catalog["gold_docs"].update(docs)
                catalog["doc_contents"].update(index.doc_content[d] for d in docs)
                catalog["gold_positions"].update(gold)
                catalog["gold_contents"].update(index.body_content[k] for k in gold)
                catalog["current_users"].add(text_key)
                catalog["full_prefixes"].add(full_prefix.digest())
                if train:
                    keep_g = np.logical_or(labels, rng.uniform(size=len(labels)) < .125)
                    keep_i = np.logical_or(members, rng.uniform(size=len(members)) < .25)
                    # RNG consumed even at positives, then positives always retained.
                    for sk, keep, start_at, truth, feature in (
                            ("g", keep_g, gp, labels, x), ("i", keep_i, ip, members, x[spans])):
                        stop = start_at + int(keep.sum())
                        require(np.array_equal(cached[sk+"y"][start_at:stop], truth[keep]), "sample labels")
                        tot["close_only_features"] += check_features(feature[keep], cached[sk+"x"][start_at:stop])
                    gp += int(keep_g.sum())
                    ip += int(keep_i.sum())
                    selected_by_domain[0] += np.bincount(index.domain[p[end[keep_g & ~labels]]], minlength=4)
                    selected_by_domain[1] += np.bincount(index.domain[p[keep_i & ~members]], minlength=4)
                else:
                    cap, baseline = index.baseline(top)
                    a_meta = cached["meta"][row].tolist()
                    cluster = catalog["clusters"].setdefault(tuple(sorted(docs)), len(catalog["clusters"]))
                    expected = [previous + local_chat + 1, cluster,
                                int(bool(last_docs & docs)) if last_docs else -1,
                                len(gold), int(members.sum() == len(gold)),
                                sum(index.words[list(gold)]), cap, len(p), int(labels.sum()), len(docs)]
                    require(expected == a_meta, ("meta mismatch", f, row))
                    require(np.array_equal(cached["grid"][ip:ip + len(p)],
                                           np.column_stack((run, index.words[p], members))), "grid")
                    require([int(gold.issubset(s)) for s in baseline] == cached["base"][row].tolist(),
                            "baseline hits")
                    require([int(sum(index.words[s])) for s in baseline] == cached["costs"][row].tolist(),
                            "baseline costs")
                    saved = cached["x"][gp:gp + len(labels)]
                    close = check_features(x, saved)
                    tot["close_only_features"] += close
                    if close:
                        # Recheck a numerical discrepancy using the source's summation order.
                        changed = np.nonzero(x != saved)[1]
                        require(np.all(np.isin(changed, [14, 31, 48, 65])), "unexpected feature column")
                        for col in changed:
                            tot["direct_sum_roundoff_column_" + str(col)] += 1
                        for channel, scores in enumerate((user, prev_b, agent[0], prev_h)):
                            cumul = np.insert(np.cumsum(scores[p]), 0, 0)
                            x[:, 14 + 17 * channel] = (cumul[end + 1] - cumul[start]) / (end - start + 1)
                        require(np.array_equal(x, saved), "prefix summation mismatch")
                    gp, ip = gp + len(labels), ip + len(p)
                    fold_gold_rows.append((docs, gold, text_key, full_prefix.digest()))
                row += 1
            current = None
            full_prefix.update(t["role"].encode())
            full_prefix.update(identity(t["utterance"]))
            if docs:
                last_docs = docs
            agent = a, length
    if train:
        require(gp == len(cached["gy"]) and ip == len(cached["iy"]), "training offsets")
        tot["kept_group_negative"] += gp - tot["group_positive"]
        tot["kept_item_negative"] += ip - tot["item_positive"]
        tot["feature_cells_checked"] += (gp + ip) * 79
    else:
        require(gp == len(cached["x"]) and ip == len(cached["grid"]) and row == len(cached["meta"]),
                "validation offsets")
        tot["feature_cells_checked"] += gp * 79
    print("PASS", split, name, dict(tot), flush=True)
    return tot, selected_by_domain, fold_gold_rows


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    docs = source("doc")
    names = sorted(docs)
    index = BodyIndex(docs, names)
    require(index.n == 35659 and names == json.loads((CACHE / "domains.json").read_bytes()), "candidate index")
    output = dict(index=dict(documents=len(index.doc_keys), positions=index.n,
                             positions_without_regex_words=int((index.words == 0).sum())))
    catalogs = {}
    negative_rows = []
    valid = []
    for train in (False, True):
        mode = "train" if train else "validation"
        talks = source("dial_" + mode)
        catalog = defaultdict(set)
        catalog["clusters"] = {}
        catalogs[mode] = catalog
        start = 0
        total = Counter()
        output[mode] = {}
        for f, name in enumerate(names):
            stats, negative, turns = fold_review(index, talks, name, f, train, start, catalog)
            output[mode][name] = stats
            total.update(stats)
            start += len(talks[name])
            if train:
                negative_rows.append(negative)
            else:
                valid.extend(turns)
        output[mode]["total"] = total
        if train:
            for kind in ("item", "group"):
                neg = total[kind + "_candidates"] - total[kind + "_positive"]
                total[kind + "_negative_rate"] = round(total["kept_" + kind + "_negative"] / neg, 8)
    train, test = catalogs["train"], catalogs["validation"]
    output["shared_unique"] = {k: dict(train=len(train[k]), validation=len(test[k]),
                                       common=len(test[k] & train[k]))
                               for k in train if k != "clusters"}
    output["heldout_as_candidate_negatives"] = {
        name: dict(groups=int(sum(x[0, f] for j, x in enumerate(negative_rows) if j != f)),
                   items=int(sum(x[1, f] for j, x in enumerate(negative_rows) if j != f)))
        for f, name in enumerate(names)}
    held_domains = {v: names.index(k[0]) for k, v in index.doc_keys.items()}
    other_docs = [{index.doc_content[k] for k in train["gold_docs"] if held_domains[k] != f}
                  for f in range(4)]
    other_spans = [{index.body_content[k] for k in train["gold_positions"] if index.domain[k] != f}
                   for f in range(4)]
    seen = Counter()
    for d, g, q, prefix in valid:
        seen["exact_doc_id_seen"] += int(bool(d & train["gold_docs"]))
        seen["all_spans_seen"] += int(g <= train["gold_positions"])
        seen["some_span_seen"] += int(bool(g & train["gold_positions"]))
        seen["same_current_user_text"] += int(q in train["current_users"])
        seen["same_entire_prefix"] += int(prefix in train["full_prefixes"])
        domain = int(index.domain[next(iter(g))])
        others = [k for k in d if index.doc_content[k] in other_docs[domain]]
        seen["other_domain_same_document_text"] += int(bool(others))
        seen["other_domain_some_equal_span_text"] += int(any(index.body_content[k] in other_spans[domain]
                                                            for k in g))
    output["validation_rows"] = seen
    print(output["shared_unique"], output["heldout_as_candidate_negatives"], dict(seen))
    out = ROOT / "data_check.json"
    raw = (json.dumps(output, indent=2, sort_keys=True) + "\n").encode()
    if args.write:
        out.write_bytes(raw)
    else:
        require(out.read_bytes().replace(b"\r\n", b"\n") == raw, "audit output")
    print("PASS raw eligibility, features, negative sampling and baselines")


if __name__ == "__main__":
    main()
