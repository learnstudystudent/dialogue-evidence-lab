"""Transfer slot correctness scoring with no prior-user history or held-out annotations."""
from .svm import HERE, OUT, ROOT, digest, dump, check, commit, np, sha256
from .inputs import blind, training, MANIFEST
from ..slots.fit import PARAMS, CAT, EASY_DENOM, SEED
from datetime import datetime, timezone
from pathlib import Path
import argparse
import json
from sklearn.preprocessing import MultiLabelBinarizer
from sklearn.ensemble import HistGradientBoostingClassifier
from sklearn.model_selection import GroupKFold

LOCK = HERE / "protocol.json"


def protocol():
    check()
    return dict(archives=MANIFEST, svm_protocol_sha256=digest(HERE / "svm_protocol.json"),
                classifier_sha256=digest(HERE/"fit.py"),
                original_params_sha256=digest(ROOT/"publiceval"/"slots"/"fit.py"),
                target="current-user request union over frames.state.requested_slots",
                label_order="sorted train vocabulary, including singleton labels",
                blind_inputs="dialogue_id and turn index, current utterance and last system utterance",
                sampling="retain any true positive, rank <= 2, or score >= -0.80; 1/20 others with weight 20",
                domain="prefix of train label before first hyphen",
                seed=SEED, params=PARAMS, categorical=CAT, easy_denom=EASY_DENOM,
                baseline="absolute SVM score", confidence_decimals=12, margin_decimals=9)


def verify():
    if json.loads(LOCK.read_bytes())["protocol"] != protocol():
        raise ValueError("reliability protocol changed")


def features(turns, x, classes, y=None):
    # Same 31 non-history features as the CrossWOZ model, with label-prefix groups.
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
    runner = ordered[i, np.where(rank[i, j] == 0, -2, -1)]
    next_abs = close[i, (arank[i, j] == 0).astype(int)]
    _, family = np.unique([c.split("-", 1)[0] for c in classes], return_inverse=True)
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
                 group_positives=group_pos[i, j])
    shared = dict(top_slot=np.argmax(x, axis=1), uncertain_slot=np.argmin(absx, axis=1),
                  maximum=ordered[:, -1], second=ordered[:, -2], third=ordered[:, -3],
                  minimum_abs=close[:, 0], second_abs=close[:, 1], third_abs=close[:, 2],
                  positives=(x >= 0).sum(1), active_sum=np.maximum(x, 0).sum(1),
                  soft_uncertainty=np.exp(-5*absx).sum(1), uncertain25=(absx < .25).sum(1),
                  uncertain50=(absx < .5).sum(1), uncertain100=(absx < 1.).sum(1),
                  row_median=ordered[:, p//2], row_std=x.std(1), turn=np.array(turns))
    feats.update({k: col[i] for k, col in shared.items()})
    mat = np.column_stack(list(feats.values()))
    if not np.isfinite(mat).all():
        raise ValueError("invalid features")
    return mat, list(feats), i, j, weight


def fit(dest):
    verify()
    base = json.loads((dest / "svm_meta.json").read_bytes())
    if (base["protocol_sha256"] != digest(HERE / "svm_protocol.json") or
            digest(dest/"svm.npz") != base["svm_sha256"]):
        raise ValueError("SVM data changed")
    with np.load(dest / "svm.npz", allow_pickle=False) as f:
        x, fold = f["train"], f["fold"]
    tr = training()
    enc = MultiLabelBinarizer()
    y = enc.fit_transform([r.slots for r in tr])
    classes = enc.classes_.tolist()
    if classes != base["classes"] or x.shape != y.shape:
        raise ValueError("wrong train vocabulary or order")
    groups = [r.dialogue_id for r in tr]
    for k, (_, heldout) in enumerate(GroupKFold(4).split(y, groups=groups), 1):
        if np.any(fold[heldout] != k):
            raise ValueError("OOF fold mismatch")
    mat, names, i, j, w = features([r.turn for r in tr], x, classes, y)
    errors = (x >= 0) != y
    counts = dict(total=int(y.size), errors=int(errors.sum()), kept_errors=int(errors[i, j].sum()),
                  positives=int(y.sum()), kept_positives=int(y[i, j].sum()), selected=len(i),
                  weight_sum=int(w.sum()), subsampled=int((w>1).sum()),
                  selected_sha256=sha256((i*x.shape[1]+j).astype("<i8").tobytes()).hexdigest())
    model = HistGradientBoostingClassifier(categorical_features=[names.index(k) for k in CAT], **PARAMS)
    model.fit(mat, errors[i, j].astype(np.uint8), sample_weight=w)
    if model.classes_.tolist() != [0, 1]:
        raise ValueError("class mapping invalid")
    return model, counts, names, classes, base


def run(dest):
    model, counts, names, classes, base = fit(dest)
    print("TRAIN", counts, flush=True)
    sums = {}
    for split in ("dev", "test"):
        rows = blind(split)
        if any(r.slots is not None for r in rows):
            raise ValueError("held-out labels supplied")
        with np.load(dest / "svm.npz", allow_pickle=False) as f:
            x = f[split]
        if x.shape != (len(rows), len(classes)) or len(rows) != base["turns"][split]:
            raise ValueError("held-out dimensions")
        mat, cols, *_ = features([r.turn for r in rows], x, classes)
        if cols != names:
            raise ValueError("stage feature mismatch")
        q = model.predict_proba(mat)[:, 0].reshape(x.shape)
        if not np.isfinite(q).all() or np.any((q < 0) | (q > 1)):
            raise ValueError("invalid probability")
        def item(r, score, conf):
            return dict(dialogue_id=r.dialogue_id, turn=r.turn,
                        slots=[c for c,s in zip(classes, score) if s>=0],
                        logits=score.tolist(), confidence=np.round(conf, 12).tolist())
        lines = (json.dumps(item(r, score, conf), ensure_ascii=False, separators=(",", ":"),
                            allow_nan=False)+"\n" for r, score, conf in zip(rows, x, q))
        sums[split] = commit(dest / (split+".jsonl"), "".join(lines).encode())
        print("FROZEN", split, len(rows), sums[split], flush=True)
        del mat
    meta = dict(classes=classes, sha=sums, splits=base["turns"], conversations=base["conversations"],
                train=counts, features=names, protocol_sha256=digest(LOCK),
                svm_meta_sha256=digest(dest / "svm_meta.json"), archives_manifest=MANIFEST)
    print("META", commit(dest / "meta.json", dump(meta)), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--outdir", type=Path, default=OUT)
    ap.add_argument("--freeze", action="store_true")
    args = ap.parse_args()
    if args.freeze:
        if not LOCK.exists():
            commit(LOCK, dump(dict(utc=datetime.now(timezone.utc).isoformat(), protocol=protocol())))
        verify()
        print("RELIABILITY PROTOCOL", digest(LOCK), flush=True)
    else:
        run(args.outdir)
