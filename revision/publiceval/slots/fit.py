"""Fit a train-only error detector for each frozen binary Request decision."""
from .oof import BASE, HERE, OUT, PINNED, SIZE, commit, digest, training, check_inputs
from pathlib import Path
from hashlib import sha256
import argparse
from datetime import datetime, timezone
import json
import platform
import numpy as np
import sklearn
import scipy
from sklearn.ensemble import HistGradientBoostingClassifier
from sklearn.model_selection import GroupKFold

LOCK = HERE / "protocol.json"
SEED = 97231
EASY_DENOM = 20
PARAMS = dict(loss="log_loss", learning_rate=.065, max_iter=135, max_leaf_nodes=10,
              l2_regularization=12., min_samples_leaf=55, early_stopping=False,
              max_bins=255, random_state=SEED)
CAT = ["slot", "family", "top_slot", "uncertain_slot"]


def packed(obj):
    return (json.dumps(obj, ensure_ascii=False, indent=2)+"\n").encode("utf-8")


def spec():
    meta = check_inputs()
    return dict(source={n: digest(HERE / n) for n in ("fit.py", "oof.py")},
                frozen_base=PINNED, base_meta=digest(BASE / "meta.json"),
                classes=meta["classes"], train_archive=meta["archives"]["train"],
                train_oof_sha256="666dee56f312f1e888a9b30325370fa22dea5f74d0294d0510295aff72dd6e96",
                params=PARAMS, categorical=CAT, seed=SEED, easy_denom=EASY_DENOM,
                keep="all true positives or predicted positives, rank <= 2, or score >= -0.80",
                target="probability of correctness of frozen SVM binary prediction",
                baseline="absolute frozen SVM margin", confidence_decimals=12)


def check_lock():
    record = json.loads(LOCK.read_bytes())
    if record["protocol"] != spec():
        raise RuntimeError("protocol mismatch")
    return record


def get_oof(dest, rows, y):
    meta = json.loads((dest / "oof_meta.json").read_bytes())
    archive = dest / "train_oof.npz"
    if digest(archive) != meta["oof_sha256"] or digest(HERE / "oof.py") != meta["script_sha256"]:
        raise RuntimeError("changed OOF sources or cache")
    if meta["oof_sha256"] != spec()["train_oof_sha256"]:
        raise RuntimeError("OOF differs from frozen training data")
    with np.load(archive, allow_pickle=False) as f:
        scores, fold = f["logits"], f["fold"]
    groups = [r.dialogue_id for r in rows]
    if scores.shape != y.shape or not np.isfinite(scores).all() or fold.shape != (len(rows),):
        raise ValueError("bad OOF dimensions")
    for k, (_, dev) in enumerate(GroupKFold(4).split(y, groups=groups), 1):
        if np.any(fold[dev] != k):
            raise ValueError("group membership mismatch")
    return scores


def eval_scores(split, classes):
    # No held-out dataset archive is opened. The only input is a frozen JSONL.
    lines = [json.loads(s) for s in (BASE / (split+".jsonl")).read_bytes().splitlines()]
    rows = [(r["dialogue_id"], r["turn"]) for r in lines]
    x = np.array([r["logits"] for r in lines], dtype=np.float64)
    if len(set(rows)) != SIZE[split][1] or x.shape != (SIZE[split][1], len(classes)):
        raise ValueError("invalid input keys or dimensions")
    if not np.isfinite(x).all() or len(set(key[0] for key in rows)) != SIZE[split][0]:
        raise ValueError("bad evaluation scores")
    for r, scores in zip(lines, x):
        if r["slots"] != [c for c, z in zip(classes, scores) if z >= 0]:
            raise ValueError("frozen scores and decisions disagree")
    return rows, x


def families(classes):
    def group(s):
        if s.startswith("酒店设施-"):
            return 1
        if s.startswith("周边"):
            return 2
        if s.endswith("地铁站"):
            return 3
        if s in ("车牌", "车型"):
            return 4
        if s in ("价格", "人均消费", "门票"):
            return 5
        if s in ("名称", "地址", "电话"):
            return 6
        return 0
    return np.array([group(s) for s in classes])


def previous_scores(keys, x):
    # Read strictly earlier user turns within a dialogue. No gold history.
    last, peak = np.full_like(x, -10.), np.full_like(x, -10.)
    prior = {}
    for i, (d, t) in enumerate(keys):
        j = prior.get(d)
        if j is not None:
            if keys[j][1] >= t:
                raise ValueError("unordered turns")
            last[i] = x[j]
            peak[i] = np.maximum(x[j], peak[j])
        prior[d] = i
    return last, peak


def features(keys, x, classes, y=None):
    # Row-major order of (turn, slot), with no feature derived from a label.
    n, p = x.shape
    absx = np.abs(x)
    rank = np.argsort(np.argsort(-x, axis=1, kind="stable"), axis=1)
    arank = np.argsort(np.argsort(absx, axis=1, kind="stable"), axis=1)
    if y is None:
        i, j = np.indices((n, p)).reshape(2, -1)
        weight = None
    else:
        dense = (y != 0) | (x >= -.80) | (rank < 2)
        keep = dense | (np.random.default_rng(SEED).integers(EASY_DENOM, size=x.shape) == 0)
        i, j = np.nonzero(keep)
        weight = np.where(dense[i, j], 1., float(EASY_DENOM))
        if np.any(((x >= 0) != y) & ~keep):
            raise AssertionError("missed training errors")
    zx, ax = x[i, j], absx[i, j]
    ordered = np.sort(x, axis=1)
    close = np.sort(absx, axis=1)
    # Compare with the strongest other slot, even when the focal label wins.
    runner = ordered[i, np.where(rank[i, j] == 0, -2, -1)]
    next_abs = close[i, (arank[i, j] == 0).astype(int)]
    last, peak = previous_scores(keys, x)
    family = families(classes)
    other = np.empty_like(x)
    group_pos = np.empty_like(x)
    for g in np.unique(family):
        subset = np.flatnonzero(family == g)
        gx = x[:, subset]
        group_pos[:, subset] = (gx >= 0).sum(1)[:, None]
        sorted_group = np.sort(gx, axis=1)
        other[:, subset] = np.where(gx == sorted_group[:, -1:],
                                    sorted_group[:, -2:-1], sorted_group[:, -1:])
    feats = dict(slot=j, family=family[j], margin=zx, absolute=ax, positive=zx >= 0,
                 rank=rank[i, j], absolute_rank=arank[i, j], runner=runner,
                 lead=zx-runner, nearest_other=next_abs, uncertainty_gap=ax-next_abs,
                 group_other=other[i, j], group_gap=zx-other[i, j],
                 group_positives=group_pos[i, j], previous=last[i, j],
                 previous_peak=peak[i, j], previous_positive=last[i, j] >= 0,
                 earlier_positive=peak[i, j] >= 0, change=zx-last[i, j])
    shared = dict(top_slot=np.argmax(x, axis=1), uncertain_slot=np.argmin(absx, axis=1),
                  maximum=ordered[:, -1], second=ordered[:, -2], third=ordered[:, -3],
                  minimum_abs=close[:, 0], second_abs=close[:, 1], third_abs=close[:, 2],
                  positives=(x >= 0).sum(1), active_sum=np.maximum(x, 0).sum(1),
                  soft_uncertainty=np.exp(-5*absx).sum(1), uncertain25=(absx < .25).sum(1),
                  uncertain50=(absx < .5).sum(1), uncertain100=(absx < 1.).sum(1),
                  row_median=ordered[:, p//2], row_std=x.std(1),
                  turn=np.array([t for _, t in keys]))
    feats.update({k: col[i] for k, col in shared.items()})
    mat = np.column_stack(list(feats.values()))
    if not np.isfinite(mat).all():
        raise ValueError("invalid features")
    return mat, list(feats), i, j, weight


def train(dest):
    check_lock()
    rows, y, meta = training()
    keys = [(r.dialogue_id, r.turn) for r in rows]
    classes = meta["classes"]
    x = get_oof(dest, rows, y)
    del rows
    err = (x >= 0) != y
    mat, names, i, j, weights = features(keys, x, classes, y)
    info = dict(total=int(y.size), errors=int(err.sum()), positive=int(y.sum()),
                rows=len(i), kept_errors=int(err[i, j].sum()), kept_gold_positive=int(y[i, j].sum()),
                weight_sum=int(weights.sum()), subsampled=int((weights > 1).sum()),
                selected_sha256=sha256((i*x.shape[1]+j).astype("<i8").tobytes()).hexdigest())
    print("FIT", info, flush=True)
    cat = [names.index(k) for k in CAT]
    model = HistGradientBoostingClassifier(categorical_features=cat, **PARAMS)
    model.fit(mat, err[i, j].astype(np.uint8), sample_weight=weights)
    if model.classes_.tolist() != [0, 1]:
        raise ValueError("error class order changed")
    return model, classes, names, info


def run(dest):
    model, classes, names, info = train(dest)
    outsha, counts = {}, {}
    for split in ("val", "test"):
        keys, x = eval_scores(split, classes)
        mat, f, *_ = features(keys, x, classes)
        if f != names:
            raise ValueError("feature name mismatch")
        q = model.predict_proba(mat)[:, 0].reshape(x.shape)
        if not np.isfinite(q).all() or np.any((q < 0) | (q > 1)):
            raise ValueError("bad probability")
        lines = [json.dumps(dict(dialogue_id=d, turn=t, confidence=np.round(row, 12).tolist()),
                            allow_nan=False, separators=(",", ":"))+"\n"
                 for (d, t), row in zip(keys, q)]
        outsha[split] = commit(dest / (split+".jsonl"), "".join(lines).encode())
        counts[split] = len(keys)
        print("FROZEN", split, len(keys), outsha[split], flush=True)
        del mat
    meta = dict(protocol_sha256=digest(LOCK), oof_meta_sha256=digest(dest / "oof_meta.json"),
                source=spec()["source"], base=PINNED, train=info, classes=classes,
                features=names, splits=counts, sha=outsha, sklearn=sklearn.__version__,
                numpy=np.__version__, scipy=scipy.__version__, python=platform.python_version())
    print("META", commit(dest / "meta.json", packed(meta)), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--outdir", default=OUT, type=Path)
    parser.add_argument("--freeze", action="store_true")
    args = parser.parse_args()
    if args.freeze:
        if not LOCK.exists():
            commit(LOCK, packed(dict(utc=datetime.now(timezone.utc).isoformat(), protocol=spec())))
        check_lock()
        print("PROTOCOL", digest(LOCK), flush=True)
    else:
        run(args.outdir)
