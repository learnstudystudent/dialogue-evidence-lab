"""Read-only independent output checks. No decoding of held-out annotation fields."""
from .fit import verify, LOCK, features
from .svm import OUT, digest, np, GroupKFold
from .inputs import HERE, DATA, ARCHIVES, MANIFEST, training, blind, project
from pathlib import Path
import argparse
import math
import json

PINS = {
    "svm_protocol.json": "1e5f081834f16c7b93fc52cf26474ca966eff2960ba9e52d7d635fb7b8a17b05",
    "protocol.json": "fde438c7bdd5f45b0cd41663b852236fa88d7ed0b920a4cc28b112109e76c252",
    "svm_meta.json": "5882d0d6e66c694f0fd30136d688b96951d3f6a439997cc85071e14f45fee82f",
    "meta.json": "16f43733ec06d63f646f3071efe65c1fbd1c7e75bc370eb2217f26e966598a0a",
    "dev.jsonl": "b36818e513360b83280157169b1038054c9d7f8d87bff06ae7858fb0e7a28d6a",
    "test.jsonl": "dcdff342037c52afb753c9d25483e6d5e07a8ad2cdde361eb820262b6f793afb",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def invariance(classes):
    # This intentionally is not valid JSON inside the dummy frame.
    # The label-blind reader must ignore that entire field.
    demo = b'''    "dialogue_id": "A",
        "frames": [arbitrary unparsed value],
        "speaker": "USER",
        "turn_id": "0",
        "utterance": "first"
        "speaker": "SYSTEM",
        "turn_id": "1",
        "utterance": "context"
        "speaker": "USER",
        "turn_id": "2",
        "utterance": "now"
'''
    a, b = project(demo)
    require(a.slots is None and b.slots is None and not a.prev and b.prev == "context", "parser")
    x = np.random.default_rng(12).normal(size=(3, len(classes)))
    all_rows, names, *_ = features([0, 2, 4], x, classes)
    focal, cols, *_ = features([2], x[1:2], classes)
    require(names == cols and len(cols) == 31, "schema")
    require(np.array_equal(all_rows[len(classes):2*len(classes)], focal), "temporal dependence")
    subset, cols, i, j, weights = features([0, 2, 4], x, classes, (x < 0).astype(int))
    require(np.array_equal(subset, all_rows[i*len(classes)+j]), "sample misalignment")
    require(len(weights) == x.size and np.all(weights == 1), "missing errors")


def audit(dest):
    verify()
    require(digest(ARCHIVES) == MANIFEST, "manifest changed")
    for name, rec in json.loads(ARCHIVES.read_bytes())["files"].items():
        require(digest(DATA/name) == rec["sha256"], "archive changed " + name)
    for name, h in PINS.items():
        file = (HERE if name.endswith("protocol.json") else dest) / name
        require(digest(file) == h, "changed file " + name)
    meta = json.loads((dest / "meta.json").read_bytes())
    base = json.loads((dest / "svm_meta.json").read_bytes())
    require(digest(dest / "svm.npz") == base["svm_sha256"], "SVM matrices")
    require(meta["protocol_sha256"] == digest(LOCK), "wrong lock")
    train = training()
    classes = sorted({c for r in train for c in r.slots})
    require(len(classes) == 46 and classes == base["classes"] == meta["classes"], "vocabulary")
    invariance(classes)
    group = [r.dialogue_id for r in train]
    seen = set(group)
    with np.load(dest / "svm.npz", allow_pickle=False) as z:
        require(z["train"].shape == (len(train), len(classes)), "OOF shape")
        for k, (a, b) in enumerate(GroupKFold(4).split(group, groups=group), 1):
            missing = set(classes)-{s for i in a for s in train[i].slots}
            require(sorted(missing) == base["folds"][k-1]["constants"], "fallback set")
            require(np.all(z["fold"][b] == k), "fold assignment")
            for s in missing:
                require(np.all(z["train"][b,classes.index(s)] == -1), "missing label fallback")
        for split, n in (("dev", 7374), ("test", 7372)):
            lines = (dest / (split+".jsonl")).read_bytes().splitlines()
            rows, logits = blind(split), z[split]
            dialogues = {r.dialogue_id for r in rows}
            require(len(lines) == len(rows) == n and logits.shape == (n, 46), "shape")
            require(len(dialogues) == 1000 and not dialogues & seen, "dialogue contamination")
            seen.update(dialogues)
            for line, turn, x in zip(lines, rows, logits):
                r = json.loads(line)
                require(set(r) == {"dialogue_id","turn","slots","logits","confidence"}, "unexpected fields")
                require(turn.slots is None and turn.turn == r["turn"] and
                        turn.dialogue_id == r["dialogue_id"], "nonmatching key")
                require(type(r["turn"]) is int and type(r["dialogue_id"]) is str, "key type")
                require(r["logits"] == x.tolist() and np.isfinite(x).all(), "margin")
                require(r["slots"] == [c for c, v in zip(classes, x) if v>=0], "binary prediction")
                require(len(r["confidence"]) == 46 and all(type(v) is float and
                        math.isfinite(v) and 0 <= v <= 1 for v in r["confidence"]), "probability")
            print("PASS", split, n, "user turns", n*46, "slot decisions")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--outdir", type=Path, default=OUT)
    audit(p.parse_args().outdir)
