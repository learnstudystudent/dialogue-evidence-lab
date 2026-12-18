"""Rebuild frozen training-only OOF margins for the slot reliability model."""
from .. import train as base  # sets BLAS/OpenMP limits before numeric imports
from ..data import ROOT, SIZE, SUMS, turns
from pathlib import Path
import argparse
import io
import json
from hashlib import sha256
from time import monotonic
import warnings
import numpy as np
from sklearn.model_selection import GroupKFold
from sklearn.preprocessing import MultiLabelBinarizer
from sklearn.exceptions import ConvergenceWarning

HERE = Path(__file__).resolve().parent
OUT = ROOT / "experiments" / "slots"
BASE = ROOT / "experiments" / "requests"
FREEZE = HERE.parent / "freeze.json"
PINNED = {
    "publiceval/train.py": "1f11106f04165b5fec015a2b5e54c67c0941024b83017c2ac0b515e94983decb",
    "publiceval/data.py": "349aeec0eda0ad6be57edc05658366b3c3a1dc2042d39ff63084f8126b426df5",
    "experiments/requests/val.jsonl": "094689ff7d34e322b9d18b4bac0d212b1bc72486e70580f34d62c78d7e19f988",
    "experiments/requests/test.jsonl": "130284c3c7cd03220db48898515e6ae484dd3d9432d346d5f21be544249b6d22",
}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def check_inputs():
    frozen = json.loads(FREEZE.read_bytes())["files"]
    for path, value in PINNED.items():
        if frozen[path] != value or digest(ROOT / path) != value:
            raise ValueError("base classifier source or predictions changed: " + path)
    meta = json.loads((BASE / "meta.json").read_bytes())
    if (meta["seed"], meta["folds"], meta["archives"]) != (base.SEED, 4, SUMS):
        raise ValueError("base training metadata changed")
    return meta


def training():
    meta = check_inputs()
    rows = turns("train", labels=True)
    enc = MultiLabelBinarizer()
    y = enc.fit_transform([r.slots for r in rows])
    if enc.classes_.tolist() != meta["classes"] or y.shape != (SIZE["train"][1], 55):
        raise ValueError("label order or training shape mismatch")
    return rows, y, meta


def commit(path, data):
    if path.exists():
        if path.read_bytes() != data:
            raise FileExistsError("frozen file differs, select another output directory: " + str(path))
    else:
        with path.open("xb") as f:
            f.write(data)
    return sha256(data).hexdigest()


def rebuild(outdir, workers):
    started = monotonic()
    warnings.filterwarnings("error", category=ConvergenceWarning)
    rows, y, meta = training()
    groups = np.array([r.dialogue_id for r in rows])
    oof = np.empty(y.shape, dtype=np.float64)
    membership = np.zeros(len(rows), dtype=np.uint8)
    folds = GroupKFold(n_splits=4).split(np.zeros(len(rows)), groups=groups)
    for k, (a, b) in enumerate(folds, 1):
        if set(groups[a]) & set(groups[b]) or np.any(membership[b]):
            raise RuntimeError("group contamination")
        tr, dev = [rows[i] for i in a], [rows[i] for i in b]
        tx, dx = base.vectorize(tr, [tr, dev])
        oof[b] = base.margins(tx, y[a], dx, workers)
        membership[b] = k
        print("train OOF", k, "rows", len(b), "dimensions", tx.shape[1],
              "elapsed", round(monotonic()-started, 1), flush=True)
        del tx, dx
    matches = int(np.all((oof >= 0) == y, axis=1).sum())
    if not np.all(membership) or not np.isfinite(oof).all() or matches != meta["oof_correct"]:
        raise RuntimeError("out-of-fold score audit failed")
    outdir.mkdir(parents=True, exist_ok=True)
    b = io.BytesIO()
    np.savez_compressed(b, logits=oof, fold=membership)
    checksum = commit(outdir / "train_oof.npz", b.getvalue())
    info = dict(oof_sha256=checksum, oof_correct=matches, workers=workers,
                seed=base.SEED, folds=np.bincount(membership)[1:].tolist(),
                train_sha256=SUMS["train"], script_sha256=digest(HERE / "oof.py"),
                train_source=PINNED["publiceval/train.py"], data_source=PINNED["publiceval/data.py"])
    commit(outdir / "oof_meta.json", (json.dumps(info, indent=2)+"\n").encode())
    print("TRAIN OOF PASS", matches, checksum, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--outdir", type=Path, default=OUT)
    parser.add_argument("--workers", type=int, default=3)
    a = parser.parse_args()
    rebuild(a.outdir, a.workers)
