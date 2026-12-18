"""Quantify numerical drift in an independent threaded LinearSVC OOF refit."""
from . import oof
import numpy as np
import io
import json


def main():
    frozen = oof.OUT / "train_oof.npz"
    if oof.digest(frozen) != json.loads((oof.OUT / "oof_meta.json").read_bytes())["oof_sha256"]:
        raise ValueError("OOF file corrupted")
    with np.load(frozen, allow_pickle=False) as f:
        x = f["logits"]
        fold = f["fold"]
    original_commit = oof.commit

    def measure(path, data):
        if path.name == "train_oof.npz":
            with np.load(io.BytesIO(data), allow_pickle=False) as f:
                xx = f["logits"]
                if not np.array_equal(fold, f["fold"]):
                    raise ValueError("folds changed")
            d = np.abs(x-xx)
            print("REPEAT", json.dumps(dict(max_abs_delta=float(d.max()),
                mean_abs_delta=float(d.mean()), sign_changes=int(((x>=0)!=(xx>=0)).sum()),
                changed_scores=int((d>0).sum()))), flush=True)
        return oof.sha256(data).hexdigest()
    # Keep the retrained logits in memory only.
    oof.commit = measure
    try:
        oof.rebuild(oof.OUT, workers=3)
    finally:
        oof.commit = original_commit


if __name__ == "__main__":
    main()
