"""Post-hoc train-only per-slot reliability controls, using frozen OOF margins."""
from ..slots import fit as cross
from ..multiwoz import fit as multi
from ..data import ROOT
from pathlib import Path
from datetime import datetime, timezone
from hashlib import sha256
import argparse
import json
import math
import platform
import warnings
import numpy as np
import scipy
from scipy.sparse import csr_matrix, hstack
import sklearn
from sklearn.preprocessing import MultiLabelBinarizer, StandardScaler, OneHotEncoder
from sklearn.isotonic import IsotonicRegression
from sklearn.linear_model import LogisticRegression
from sklearn.model_selection import GroupKFold
from sklearn.exceptions import ConvergenceWarning

HERE = Path(__file__).resolve().parent
LOCK = HERE / "protocol.json"
OUT = ROOT / "experiments" / "baselines"
SPLITS = {"crosswoz": ("val", "test"), "multiwoz": ("dev", "test")}
INP = {"crosswoz": ROOT/"experiments"/"requests", "multiwoz": ROOT/"experiments"/"multiwoz"}
SHRINK = 10.
DECIMALS = 12
LOGIT = dict(C=1., penalty="l2", solver="lbfgs", tol=1e-8, max_iter=1000, random_state=97231)
FIT_FILES = [
    "publiceval/baselines/fit.py", "publiceval/slots/fit.py", "publiceval/slots/oof.py",
    "publiceval/slots/protocol.json", "publiceval/data.py", "publiceval/train.py",
    "publiceval/multiwoz/fit.py", "publiceval/multiwoz/inputs.py", "publiceval/multiwoz/fetch.py",
    "publiceval/multiwoz/svm.py", "publiceval/multiwoz/archives.json",
    "publiceval/multiwoz/protocol.json", "publiceval/multiwoz/svm_protocol.json",
    "experiments/requests/meta.json", "experiments/requests/val.jsonl",
    "experiments/requests/test.jsonl", "experiments/slots/train_oof.npz",
    "experiments/slots/oof_meta.json", "experiments/slots/meta.json",
    "experiments/multiwoz/svm.npz", "experiments/multiwoz/svm_meta.json",
    "experiments/multiwoz/meta.json", "experiments/multiwoz/dev.jsonl",
    "experiments/multiwoz/test.jsonl",
]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def commit(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        if path.read_bytes() != data:
            raise RuntimeError("frozen output differs " + str(path))
    else:
        with path.open("xb") as f:
            f.write(data)
    return sha256(data).hexdigest()


def dump(data):
    return (json.dumps(data, ensure_ascii=False, indent=2)+"\n").encode()


def protocol():
    cross.check_lock()
    multi.verify()
    return dict(status="post-hoc exploratory controls; original primary scores predate these controls",
        inputs={name:digest(ROOT / name) for name in FIT_FILES},
        objective="P(frozen SVM binary decision is correct)",
        scalar="nondecreasing isotonic on abs(margin), out of range clipped",
        pooled="all slots with same predicted sign; fit on all OOF decisions",
        local="slot and predicted sign, weight k/(k+10), k=min(errors,correct); empty groups use pool",
        shrink=SHRINK, logistic=LOGIT, features="same 36/31 columns and weighted sample as prior slot model",
        transform="weighted standardized continuous columns, one-hot categorical and slot-by-sign",
        splits=SPLITS, decimals=DECIMALS)


def verify():
    if json.loads(LOCK.read_bytes())["protocol"] != json.loads(dump(protocol())):
        raise RuntimeError("baseline specification or upstream artifact changed")


def data(corpus):
    if corpus == "crosswoz":
        rows, y, base = cross.training()
        labels = base["classes"]
        x = cross.get_oof(cross.OUT, rows, y)
        selected = json.loads((cross.OUT/"meta.json").read_bytes())["train"]["selected_sha256"]
    else:
        rows = multi.training()
        enc = MultiLabelBinarizer()
        y = enc.fit_transform([r.slots for r in rows])
        labels = enc.classes_.tolist()
        base = json.loads((multi.OUT/"svm_meta.json").read_bytes())
        selected = json.loads((multi.OUT/"meta.json").read_bytes())["train"]["selected_sha256"]
        with np.load(multi.OUT/"svm.npz", allow_pickle=False) as z:
            x, fold = z["train"], z["fold"]
        groups = [r.dialogue_id for r in rows]
        for k, (_, heldout) in enumerate(GroupKFold(4).split(y, groups=groups), 1):
            if np.any(fold[heldout] != k):
                raise ValueError("fold mismatch")
    if labels != base["classes"] or x.shape != y.shape or not np.isfinite(x).all():
        raise ValueError("vocabulary, shape or values changed")
    return [(r.dialogue_id, r.turn) for r in rows], labels, x, y, selected


def evaluation(corpus, split, classes):
    rows = [json.loads(s) for s in (INP[corpus]/(split+".jsonl")).read_bytes().splitlines()]
    keys = [(r["dialogue_id"],r["turn"]) for r in rows]
    margins = np.array([r["logits"] for r in rows], dtype=np.float64)
    if corpus == "multiwoz":
        with np.load(multi.OUT/"svm.npz", allow_pickle=False) as z:
            if not np.array_equal(margins, z[split]):
                raise ValueError("held-out SVM cache mismatch")
    if len(set(keys)) != len(rows) or margins.shape != (len(rows), len(classes)):
        raise ValueError("held-out shape or keys invalid")
    for r, score in zip(rows, margins):
        if r["slots"] != [c for c, s in zip(classes, score) if s >= 0]:
            raise ValueError("frozen labels inconsistent with SVM decision")
    return keys, margins


def features(corpus, keys, x, labels, y=None):
    if corpus == "crosswoz":
        return cross.features(keys, x, labels, y)
    return multi.features([t for _, t in keys], x, labels, y)


def monotone(a, correct):
    return IsotonicRegression(increasing=True, out_of_bounds="clip").fit(a, correct)


class GroupIsotonic:
    def fit(self, x, correct):
        positive, a = x >= 0, np.abs(x)
        self.global_curves, self.local, self.counts = {}, {}, []
        for sign in (False, True):
            mask = positive == sign
            self.global_curves[sign] = monotone(a[mask], correct[mask])
            for j in range(x.shape[1]):
                keep = mask[:, j]
                acc = correct[keep, j]
                n = int(len(acc))
                errors = n-int(acc.sum())
                k = min(errors, n-errors)
                self.counts.append((j, int(sign), n, errors))
                if k:
                    self.local[j, sign] = (k/(k+SHRINK), monotone(a[keep, j], acc))
        return self

    def predict(self, x):
        out = np.empty_like(x)
        for j in range(x.shape[1]):
            for sign in (False, True):
                mask = (x[:, j] >= 0) == sign
                if not mask.any():
                    continue
                a = np.abs(x[mask, j])
                score = self.global_curves[sign].predict(a)
                if (j, sign) in self.local:
                    w, local = self.local[j, sign]
                    score = w*local.predict(a) + (1-w)*score
                if np.any(np.diff(score[np.argsort(a)]) < -1e-13):
                    raise RuntimeError("monotonicity violation")
                out[mask, j] = score
        return out


class LinearControl:
    def transform(self, z, columns, weights=None):
        cats = [columns.index(k) for k in cross.CAT]
        continuous = [i for i in range(len(columns)) if i not in cats]
        a = z[:, continuous]
        b = np.column_stack((z[:, cats], 2*z[:, columns.index("slot")]+z[:,columns.index("positive")]))
        if weights is not None:
            self.columns = columns
            self.scale = StandardScaler().fit(a, sample_weight=weights)
            self.one_hot = OneHotEncoder(handle_unknown="ignore", sparse_output=True).fit(b)
        if self.columns != columns:
            raise ValueError("linear baseline feature mismatch")
        return hstack((csr_matrix(self.scale.transform(a)), self.one_hot.transform(b)), format="csr")

    def fit(self, corpus, keys, x, labels, y, correct, expected):
        z, columns, i, j, weights = features(corpus, keys, x, labels, y)
        selected = sha256((i*x.shape[1]+j).astype("<i8").tobytes()).hexdigest()
        if selected != expected:
            raise ValueError("training sample differs from original slot model")
        design = self.transform(z, columns, weights)
        self.clf = LogisticRegression(**LOGIT).fit(design, correct[i,j].astype(int), sample_weight=weights)
        if self.clf.classes_.tolist() != [0,1]:
            raise ValueError("unexpected response codes")
        self.meta = dict(sampling_sha256=selected, design=list(design.shape),
                         weights=int(weights.sum()), features=columns, iterations=int(self.clf.n_iter_[0]))
        return self

    def predict(self, corpus, keys, x, classes):
        z, cols, *_ = features(corpus, keys, x, classes)
        design = self.transform(z, cols)
        return self.clf.predict_proba(design)[:, 1].reshape(x.shape)


def emit(dest, keys, iso, log):
    if iso.shape != log.shape or iso.shape[0] != len(keys):
        raise ValueError("output shape mismatch")
    for p in (iso, log):
        if np.any((p<0) | (p>1)) or not np.isfinite(p).all():
            raise ValueError("invalid confidence")
    text = (json.dumps(dict(dialogue_id=d, turn=t, iso=a.tolist(), logistic=b.tolist()),
                       allow_nan=False, separators=(",", ":"))+"\n"
            for (d,t), a, b in zip(keys, np.round(iso, DECIMALS), np.round(log, DECIMALS)))
    return commit(dest, "".join(text).encode("utf-8"))


def run(dest):
    warnings.filterwarnings("error", category=ConvergenceWarning)
    verify()
    results = {}
    for corpus, splits in SPLITS.items():
        keys, labels, x, y, expected = data(corpus)
        correct = ((x >= 0) == y).astype(np.float64)
        iso = GroupIsotonic().fit(x, correct)
        print(corpus, "train isotonic", len(iso.local), "local curves", flush=True)
        lr = LinearControl().fit(corpus, keys, x, labels, y, correct, expected)
        print(corpus, "train logistic", lr.meta["design"], "iterations", lr.meta["iterations"], flush=True)
        res = dict(classes=labels, training_decisions=int(y.size), iso_group_stats=iso.counts,
                   logistic=lr.meta, turns={}, sha={})
        for split in splits:
            k, m = evaluation(corpus, split, labels)
            score1 = iso.predict(m)
            score2 = lr.predict(corpus, k, m, labels)
            checksum = emit(dest/corpus/(split+".jsonl"), k, score1, score2)
            res["turns"][split], res["sha"][split] = len(k), checksum
            print("FROZEN", corpus, split, len(k), checksum, flush=True)
        results[corpus] = res
    meta = dict(protocol_sha256=digest(LOCK), corpora=results, source_sha256=digest(HERE/"fit.py"),
                python=platform.python_version(), numpy=np.__version__,
                scipy=scipy.__version__, sklearn=sklearn.__version__)
    print("META", commit(dest/"meta.json", dump(meta)), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--freeze", action="store_true")
    ap.add_argument("--outdir", type=Path, default=OUT)
    a = ap.parse_args()
    if a.freeze:
        if not LOCK.exists():
            commit(LOCK, dump(dict(utc=datetime.now(timezone.utc).isoformat(), protocol=protocol())))
        verify()
        print("PROTOCOL", digest(LOCK), flush=True)
    else:
        run(a.outdir)
