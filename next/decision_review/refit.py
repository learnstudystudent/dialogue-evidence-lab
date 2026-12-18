"""Independently fit each model in memory against local training matrices. No saved estimator."""
import os
os.environ["OMP_NUM_THREADS"] = "6"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import argparse
import gc
from hashlib import sha256
import json
from pathlib import Path

import numpy as np
import sklearn
from sklearn.ensemble import HistGradientBoostingClassifier
from threadpoolctl import threadpool_limits

ROOT = Path(__file__).resolve().parent
DEC = ROOT.parent / "decision"
CACHE = DEC / ".cache"


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def fit_one(hold, task, target):
    sources = [f for f in range(4) if f != hold]
    inference = [hold] if hold is not None else list(range(4))
    label = str(hold) if hold is not None else "all"
    entry = target["training"]["folds"][label]
    require(entry["training"] == sources and entry["evaluation"] == inference, "split")
    samples, truth = [], []
    for f in sources:
        with np.load(CACHE / f"train_{f}.npz", allow_pickle=False) as z:
            samples.append(z[task + "x"])
            truth.append(z[task + "y"])
    x, y = np.vstack(samples), np.hstack(truth)
    del samples, truth
    require(np.all(np.isfinite(x)) and x.shape[1] == 79 and y.dtype == np.bool_, "training table")
    require(task != "i" or np.all(x[:, 0] == 1), "individual model input")
    record = dict(samples=len(y), features=x.shape[1], positive=int(y.sum()))
    require(record == entry[task], "training totals")
    learner = HistGradientBoostingClassifier(loss="log_loss", learning_rate=.1, max_iter=80,
                                            max_leaf_nodes=31, min_samples_leaf=40,
                                            l2_regularization=1., early_stopping=False,
                                            random_state=20261216)
    with threadpool_limits(6, user_api="openmp"):
        learner.fit(x, y)
    del x, y
    require(learner.n_iter_ == 80 and learner.classes_.tolist() == [False, True], "model metadata")
    record["verified"] = {}
    for f in inference:
        # No gold, costs or reference counts. Validation is opened only after fit.
        with np.load(CACHE / f"validation_{f}.npz", allow_pickle=False) as z:
            features = z["x"]
        if task == "i":
            features = features[features[:, 0] == 1]
        with threadpool_limits(6, user_api="openmp"):
            p = learner.predict_proba(features)[:, 1]
        # Equivalent odds correction in the directly sampled probability space.
        sampling = 1 / 8 if task == "g" else 1 / 4
        adjusted = (sampling * p) / ((1 - p) + sampling * p)
        weights = (adjusted * 1_000_000_000 + .5).astype("<i8")
        gold = np.load(CACHE / f"score_{label}_{f}_{task}.npy", allow_pickle=False)
        require(np.array_equal(gold, weights), ("score disagreement", label, f, task,
                                                 int(np.count_nonzero(gold != weights))))
        digest = sha256(weights.tobytes()).hexdigest()
        require(entry["scores"][str(f) + task] == digest, "hash mismatch")
        record["verified"][str(f)] = dict(rows=len(weights), sha256=digest)
    print("PASS", label, task, "train", record["samples"], "validation",
          sum(v["rows"] for v in record["verified"].values()), flush=True)
    return record


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    target = json.loads((DEC / "results.json").read_bytes())
    require(sklearn.__version__ == target["training"]["sklearn"], "sklearn version")
    require(np.__version__ == target["training"]["numpy"], "numpy version")
    record = {"sklearn": sklearn.__version__, "numpy": np.__version__, "models": {}}
    for fold in (0, 1, 2, 3, None):
        for task in "gi":
            key = str(fold if fold is not None else "all") + "_" + task
            record["models"][key] = fit_one(fold, task, target)
            gc.collect()
    raw = (json.dumps(record, indent=2, sort_keys=True) + "\n").encode()
    out = ROOT / "refit.json"
    if args.write:
        out.write_bytes(raw)
    else:
        require(out.read_bytes().replace(b"\r\n", b"\n") == raw, "refit result")
    print("PASS ten independent fits, all score elements and hashes")


if __name__ == "__main__":
    main()
