"""CrossWOZ SVM configuration. Separate processes isolate liblinear random seeds."""
from .. import train as base
from .inputs import HERE, OUT, training, blind, MANIFEST
from .fetch import commit, sha256, ROOT
from pathlib import Path
from time import monotonic
from datetime import datetime, timezone
from multiprocessing import get_context
import argparse
import io
import json
import platform
import warnings
import numpy as np
from sklearn.exceptions import ConvergenceWarning
from sklearn.model_selection import GroupKFold
from sklearn.preprocessing import MultiLabelBinarizer
from sklearn.svm import LinearSVC

WORKERS = 4
LOCK = HERE / "svm_protocol.json"
SETTING = dict(C=4, dual=True, max_iter=4000, tol=1e-4)


def digest(f):
    return sha256(f.read_bytes()).hexdigest()


def dump(d):
    return (json.dumps(d, ensure_ascii=False, indent=2)+"\n").encode()


def spec():
    source = {name:digest(HERE / name) for name in ("svm.py", "inputs.py", "fetch.py")}
    source.update({name:digest(ROOT/"publiceval"/name) for name in ("train.py", "data.py")})
    return dict(source=source, archives=MANIFEST, fold="GroupKFold(4) by dialogue_id",
                seed=base.SEED, workers=WORKERS, linear_svc=SETTING,
                constant="without positives return -1, without negatives +1")


def check():
    if json.loads(LOCK.read_bytes())["protocol"] != spec():
        raise RuntimeError("base protocol changed")


def init(tx, dx, y):
    global XTRAIN, XDEV, Y
    XTRAIN, XDEV, Y = tx, dx, y
    warnings.filterwarnings("error", category=ConvergenceWarning)


def column(k):
    if not Y[:, k].any() or Y[:, k].all():
        return np.full(XDEV.shape[0], 1. if Y[0, k] else -1.)
    clf = LinearSVC(random_state=base.SEED+k, **SETTING)
    clf.fit(XTRAIN, Y[:, k])
    return clf.decision_function(XDEV)


def svm(learn, query, y):
    tx, dx = base.vectorize(learn, [learn, query])
    with get_context("spawn").Pool(WORKERS, initializer=init, initargs=(tx, dx, y)) as pool:
        x = np.column_stack(pool.map(column, range(y.shape[1]), chunksize=1))
    if x.shape != (len(query), y.shape[1]) or not np.isfinite(x).all():
        raise ValueError("invalid margins")
    return np.round(x, 9), tx.shape[1]


def run(dest):
    start = monotonic()
    check()
    tr = training()
    enc = MultiLabelBinarizer()
    y = enc.fit_transform([r.slots for r in tr])
    classes = enc.classes_.tolist()
    if len(classes) != 46:
        raise ValueError("train vocabulary changed")
    groups = np.array([r.dialogue_id for r in tr])
    fold = np.zeros(len(tr), dtype=np.uint8)
    scores = np.zeros_like(y, dtype=np.float64)
    stats = []
    print("TRAIN", len(tr), len(set(groups)), len(classes), flush=True)
    for k, (a, b) in enumerate(GroupKFold(4).split(y, groups=groups), 1):
        if set(groups[a]) & set(groups[b]) or np.any(fold[b]):
            raise ValueError("dialogue split contamination")
        fold[b] = k
        scores[b], nfeatures = svm([tr[i] for i in a], [tr[i] for i in b], y[a])
        singleclass = np.flatnonzero(np.ptp(y[a], axis=0) == 0)
        stats.append(dict(fold=k, training=len(a), heldout=len(b), features=nfeatures,
                          constants=[classes[i] for i in singleclass]))
        print("TRAIN FOLD", k, nfeatures, len(singleclass), "elapsed", round(monotonic()-start,1), flush=True)
    if np.any(fold == 0):
        raise ValueError("missing fold")
    dev, test = blind("dev"), blind("test")
    for part in (dev, test):
        if any(r.slots is not None for r in part):
            raise RuntimeError("unexpected labels")
    partitions = [set(x.dialogue_id for x in part) for part in (tr, dev, test)]
    if len(set.union(*partitions)) != sum(map(len, partitions)):
        raise ValueError("dialogue id overlap across splits")
    final, dims = svm(tr, dev+test, y)
    z = io.BytesIO()
    np.savez_compressed(z, train=scores, fold=fold, dev=final[:len(dev)], test=final[len(dev):])
    stamp = commit(dest / "svm.npz", z.getvalue())
    metadata = dict(classes=classes, folds=stats, dimensions=dims,
                    turns=dict(train=len(tr), dev=len(dev), test=len(test)),
                    conversations=dict(zip(("train","dev","test"), map(len, partitions))),
                    svm_sha256=stamp, protocol_sha256=digest(LOCK),
                    numpy=np.__version__, scipy=base.scipy.__version__,
                    sklearn=base.sklearn.__version__, python=platform.python_version())
    print("SVM PASS", stamp, commit(dest/"svm_meta.json", dump(metadata)),
          "elapsed", round(monotonic()-start, 1), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--outdir", type=Path, default=OUT)
    ap.add_argument("--freeze", action="store_true")
    args = ap.parse_args()
    if args.freeze:
        if not LOCK.exists():
            commit(LOCK, dump(dict(utc=datetime.now(timezone.utc).isoformat(), protocol=spec())))
        check()
        print("SVM PROTOCOL", digest(LOCK), flush=True)
    else:
        run(args.outdir)
