"""Post-hoc diagnostics for repeated documents and dialogue clustering. Not a new primary test."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent
DEC = ROOT.parent / "decision"
CACHE = DEC / ".cache"
SRC = ROOT.parents[1] / "frontiers" / "dialogue_history" / ".cache"
SEED = 20261216
OPPONENTS = "FIMG"


def require(v, note):
    if not v:
        raise AssertionError(note)


def dialogs(split):
    name = f"multidoc2dial_dial_{split}.json"
    file = next(folder / name for folder in (SRC, CACHE) if (folder / name).is_file())
    expected = {"validation": "ce063938b53d96f6128275d76c0ba967a435e3d865d011aaeb6461c2538b2ce4",
                "train": "c9a6ef2e0be22306429e0affa51c2ca164b2808a89a999e7756700170ed15d96"}
    raw = file.read_bytes()
    require(sha256(raw).hexdigest() == expected[split], split)
    return json.loads(raw)["dial_data"]


def observations(split):
    talks = dialogs(split)
    for name in sorted(talks):
        for chat in talks[name]:
            context = []
            agent_seen = False
            for t in chat["turns"]:
                if agent_seen and context[-1][0] == "user" and t["role"] == "agent" and t["references"]:
                    docs = {(name, r["doc_id"]) for r in t["references"]}
                    all_refs = {(name, r["doc_id"], r["id_sp"]) for r in t["references"]}
                    yield name, docs, all_refs, tuple(context)
                agent_seen |= t["role"] == "agent"
                context.append((t["role"], " ".join(t["utterance"].casefold().split())))


def repetition():
    train_docs, train_spans, train_ctx = set(), set(), set()
    by_domain = {}
    for name, docs, spans, ctx in observations("train"):
        train_docs |= docs
        train_spans |= spans
        train_ctx.add(ctx)
        by_domain.setdefault(name, set()).add(ctx)
    flags = []
    for name, docs, spans, ctx in observations("validation"):
        flags.append((bool(docs & train_docs), spans <= train_spans, ctx in train_ctx,
                      any(ctx in seen for nm, seen in by_domain.items() if nm != name)))
    return np.asarray(flags, bool).T


def load(mode):
    data = []
    for f in range(4):
        label = f if mode == "held_out" else "all"
        with np.load(CACHE / f"validation_{f}.npz", allow_pickle=False) as z:
            meta, f_hits = z["meta"], z["base"][:, 10]
        with np.load(CACHE / f"decoded_{label}_{f}.npz", allow_pickle=False) as z:
            y = z["y"][:, 4:8]
        data.append((np.column_stack((np.repeat(f, len(y)), meta[:, :4])),
                     y[:, 0:1] - np.column_stack((f_hits, y[:, 1:]))))
    tags, delta = [np.concatenate(x).astype(np.int64) for x in zip(*data)]
    expected = [813, 53, 38, 71] if mode == "held_out" else [854, 47, 27, 62]
    require(delta.sum(axis=0).tolist() == expected, "base comparison")
    return tags, delta


def summary(delta):
    return dict(n=len(delta), net=dict(zip(OPPONENTS, map(int, delta.sum(axis=0)))),
                pp=dict(zip(OPPONENTS, (100 * delta.mean(axis=0)).round(6).tolist())) if len(delta) else {})


def influence(delta, tags):
    keys, inv = np.unique(tags, return_inverse=True)
    sizes = np.bincount(inv)
    by_key = np.zeros((len(keys), 4), dtype=np.int64)
    np.add.at(by_key, inv, delta)
    net = delta.sum(axis=0) - by_key
    rates = 100 * net / (len(delta) - sizes[:, None])
    return dict(clusters=len(keys), largest=int(sizes.max()),
                remaining={q: {"net": [int(net[:, j].min()), int(net[:, j].max())],
                               "pp": [round(float(rates[:, j].min()), 6),
                                      round(float(rates[:, j].max()), 6)],
                               "clusters_positive": int((by_key[:, j] > 0).sum()),
                               "clusters_negative": int((by_key[:, j] < 0).sum())}
                           for j, q in enumerate(OPPONENTS)})


def crossed(delta, tags):
    nc, c = np.unique(tags[:, 1], return_inverse=True)
    nd, d = np.unique(tags[:, 2], return_inverse=True)
    rng = np.random.Generator(np.random.PCG64(SEED))
    # Independent uniform resamples with replacement at each axis.
    draws, ns = [], []
    def multiplicities(n):
        choices = rng.integers(0, n, (100, n))
        counts = np.zeros((100, n), dtype=np.int64)
        np.add.at(counts, (np.arange(100)[:, None], choices), 1)
        return counts
    for _ in range(100):
        weights = multiplicities(len(nc))[:, c] * multiplicities(len(nd))[:, d]
        den = weights.sum(axis=1)
        require(den.min() > 0, "empty resample")
        draws.append(100 * (weights @ delta) / den[:, None])
        ns.extend(den)
    result = np.concatenate(draws)
    interval = np.percentile(result, [2.5, 97.5], axis=0).round(6).T.tolist()
    return dict(replicates=len(result), seed=SEED, min_rounds=int(min(ns)), max_rounds=int(max(ns)),
                percentile_pp=dict(zip(OPPONENTS, interval)))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    doc, all_seen, same_ctx, same_ctx_other = repetition()
    require((len(doc), int(doc.sum()), int(all_seen.sum()), int(same_ctx.sum())) ==
            (3766, 1948, 1619, 2), "overlap independently counted")
    results = {}
    for mode in ("held_out", "pooled"):
        tag, delta = load(mode)
        record = results[mode] = dict(
            crossed=crossed(delta, tag),
            delete_one={label: influence(delta, tag[:, j]) for j, label in
                        enumerate(("domain", "dialogue", "document"))},
            overlap={label: summary(delta[x]) for label, x in (
                ("same_training_doc", doc), ("new_training_doc", ~doc),
                ("all_positions_seen", all_seen), ("some_positions_new", ~all_seen),
                ("same_training_prefix", same_ctx), ("same_other_domain_training_prefix", same_ctx_other),
                ("drop_repeated_prefixes", ~same_ctx), ("same_doc_as_prior", tag[:, 3] == 1),
                ("changed_doc", tag[:, 3] == 0), ("single_span", tag[:, 4] == 1),
                ("multiple_spans", tag[:, 4] > 1))})
        print(mode, record["crossed"], record["delete_one"]["document"]["remaining"])
        print({k: (v["n"], v["net"]) for k, v in record["overlap"].items()})
    raw = (json.dumps(results, indent=2, sort_keys=True) + "\n").encode()
    path = ROOT / "stress.json"
    if args.write:
        path.write_bytes(raw)
    else:
        require(path.read_bytes().replace(b"\r\n", b"\n") == raw, "stress mismatch")
    print("PASS post-hoc stress tests")


if __name__ == "__main__":
    main()
