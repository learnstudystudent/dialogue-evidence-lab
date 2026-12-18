"""Fold-local vectorizers and classifiers. No training text is persisted."""
from .plan import core, check, OUT, BASE, LOCK, FOLDS, PARALLEL, SLOTS, digest, write
from ..referrals.data import training
from sklearn.model_selection import GroupKFold
from sklearn.svm import LinearSVC
from sklearn.exceptions import ConvergenceWarning
from scipy.sparse import hstack
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
from time import monotonic
from pathlib import Path
import numpy as np
import warnings
import argparse
import json
import io


def partition(rows):
    groups = np.array([r.key for r in rows])
    return list(GroupKFold(FOLDS).split(np.zeros(len(rows)),groups=groups))


def fold_fit(index):
    warnings.filterwarnings("error",category=ConvergenceWarning)
    start = monotonic()
    rows, actions, classes, _, _ = training()
    a, b = partition(rows)[index]
    tr, held = [rows[i] for i in a], [rows[i] for i in b]
    if {r.key for r in tr} & {r.key for r in held}:
        raise ValueError("group leakage")
    # The global class table gives output column names only. The training fold
    # contributes all fitting observations and all actual decision candidates.
    y = core.make_targets([actions[i] for i in a], classes)
    blocks = [core.matrix(definition,tr,held) for definition in core.LOCAL+core.EXTRA]
    dims = [x.shape[1] for x, _ in blocks]
    tx, dx = [hstack(group,format="csr") for group in zip(*blocks)]
    del blocks
    values = np.full((len(b),len(SLOTS),max(map(len,classes.values()))), -np.inf, dtype=np.float32)
    missing = {}
    for j, s in enumerate(SLOTS):
        clf = LinearSVC(random_state=core.SEED+j, **core.PARAMS)
        clf.fit(tx,y[:,j])
        predicted = clf.decision_function(dx)
        if len(clf.classes_) < 3 or not np.isfinite(predicted).all():
            raise RuntimeError("invalid fold margins")
        values[:,j,clf.classes_] = predicted
        missing[s] = [name for c,name in enumerate(classes[s]) if c not in clf.classes_]
    record = dict(fold=index+1,training=len(a),heldout=len(b),heldout_groups=len({r.key for r in held}),
                  dimensions=dims,missing=missing)
    print("OOF",index+1,len(b),round(monotonic()-start,1),flush=True)
    return b,values,record


def run(dest, save=write):
    check()
    start = monotonic()
    tr, _, classes, _, _ = training()
    if classes != json.loads((BASE/"meta.json").read_bytes())["classes"]:
        raise RuntimeError("training classes changed")
    scores = np.full((len(tr),4,7),-np.inf,dtype=np.float32)
    fold = np.zeros(len(tr),dtype=np.uint8)
    stats = []
    with ProcessPoolExecutor(max_workers=PARALLEL,mp_context=get_context("spawn")) as pool:
        for idx, predictions, record in pool.map(fold_fit,range(FOLDS)):
            if fold[idx].any():
                raise RuntimeError("duplicate OOF index")
            scores[idx] = predictions
            fold[idx] = record["fold"]
            stats.append(record)
    if not fold.all():
        raise RuntimeError("missing OOF index")
    z = io.BytesIO()
    np.savez_compressed(z,dialogue_id=np.array([r.key for r in tr],dtype=str),
                        turn=np.array([r.index for r in tr],dtype=np.int32),
                        fold=fold, prefix_scores=scores)
    sha = save(dest/"train_oof.npz",z.getvalue())
    meta = dict(train_oof_sha256=sha,plan_sha256=digest(LOCK),slots=list(SLOTS),classes=classes,
                folds=stats, versions=dict(sklearn=core.sklearn.__version__,numpy=np.__version__,
                scipy=core.scipy.__version__,python=core.platform.python_version()))
    print("OOF PASS",sha,save(dest/"oof_meta.json",core.dumps(meta)),
          "elapsed", round(monotonic()-start,1),flush=True)


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--outdir",type=Path,default=OUT)
    run(parser.parse_args().outdir)
