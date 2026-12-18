"""Solver-only retry after the train-only LBFGS iteration limit, before any prediction."""
from . import fit as b
from sklearn.linear_model import LogisticRegression
import argparse
import json

LOCK = b.HERE / "retry_protocol.json"
ORIGINAL = "641a5acfee7218f05b00ff9e3b656fc101e65c96e201456bd6d6998472a50c79"
PARAMS = dict(b.LOGIT, solver="newton-cg")


def spec():
    b.verify()
    if b.digest(b.LOCK) != ORIGINAL:
        raise ValueError("original protocol changed")
    return dict(original_protocol_sha256=ORIGINAL, source=b.digest(b.HERE/"retry.py"),
                reason="LBFGS 1000 iterations reached on CrossWOZ training before any held-out prediction",
                change="only solver replaced by Newton-CG", logistic=PARAMS)


def check():
    if json.loads(LOCK.read_bytes())["protocol"] != spec():
        raise ValueError("solver retry mismatch")


class NewtonControl(b.LinearControl):
    def fit(self, corpus, keys, x, labels, y, correct, expected):
        z, columns, i, j, weights = b.features(corpus, keys, x, labels, y)
        selected = b.sha256((i*x.shape[1]+j).astype("<i8").tobytes()).hexdigest()
        if selected != expected:
            raise ValueError("training sample differs from original slot model")
        design = self.transform(z, columns, weights)
        self.clf = LogisticRegression(**PARAMS).fit(design, correct[i,j].astype(int), sample_weight=weights)
        if self.clf.classes_.tolist() != [0,1]:
            raise ValueError("unexpected response codes")
        self.meta = dict(sampling_sha256=selected, design=list(design.shape),
                         weights=int(weights.sum()), features=columns, iterations=int(self.clf.n_iter_[0]))
        return self


def run(dest):
    b.warnings.filterwarnings("error", category=b.ConvergenceWarning)
    check()
    results = {}
    for corpus, splits in b.SPLITS.items():
        keys, labels, x, y, expected = b.data(corpus)
        correct = ((x >= 0) == y).astype(b.np.float64)
        iso = b.GroupIsotonic().fit(x, correct)
        print(corpus, "train isotonic", len(iso.local), "local curves", flush=True)
        lr = NewtonControl().fit(corpus, keys, x, labels, y, correct, expected)
        print(corpus, "train logistic", lr.meta["design"], "iterations", lr.meta["iterations"], flush=True)
        res = dict(classes=labels, training_decisions=int(y.size), iso_group_stats=iso.counts,
                   logistic=lr.meta, turns={}, sha={})
        for split in splits:
            k, m = b.evaluation(corpus, split, labels)
            score1 = iso.predict(m)
            score2 = lr.predict(corpus, k, m, labels)
            checksum = b.emit(dest/corpus/(split+".jsonl"), k, score1, score2)
            res["turns"][split], res["sha"][split] = len(k), checksum
            print("FROZEN", corpus, split, len(k), checksum, flush=True)
        results[corpus] = res
    meta = dict(protocol_sha256=b.digest(b.LOCK), retry_protocol_sha256=b.digest(LOCK),
                corpora=results, source_sha256=b.digest(b.HERE/"fit.py"),
                retry_source_sha256=b.digest(b.HERE/"retry.py"),
                python=b.platform.python_version(), numpy=b.np.__version__,
                scipy=b.scipy.__version__, sklearn=b.sklearn.__version__)
    print("META", b.commit(dest/"meta.json", b.dump(meta)), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--freeze", action="store_true")
    ap.add_argument("--outdir", type=b.Path, default=b.OUT)
    a = ap.parse_args()
    if a.freeze:
        if not LOCK.exists():
            b.commit(LOCK, b.dump(dict(utc=b.datetime.now(b.timezone.utc).isoformat(), protocol=spec())))
        check()
        print("RETRY PROTOCOL", b.digest(LOCK), flush=True)
    else:
        run(a.outdir)
