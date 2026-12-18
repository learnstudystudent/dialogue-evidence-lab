"""Read-only standard-library audit. Never reads a CrossWOZ source archive."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import math

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = ROOT / "experiments" / "requests"
OUT = ROOT / "experiments" / "slots"
HASH = {
    "protocol.json": "49539f1b9125116a04fdb479b47545e30da3c0a70695f773ef79e92d430ed1f5",
    "meta.json": "e58bac081af64d2d6115cb24562ad88c1c6417db4db8ed463ab228cd2f6aae0e",
    "val.jsonl": "efbb83442879d0669c24760bd65aa2dcd06459574e36796990edb80612cee401",
    "test.jsonl": "216ff56a72e48e8e8a6746030ae710a42e4dc6a8ac82529f3f91f4938da11244",
}


def check_digest(path, value):
    if sha256(path.read_bytes()).hexdigest() != value:
        raise ValueError("checksum mismatch: " + str(path))


def audit(dest):
    lock = HERE / "protocol.json"
    check_digest(lock, HASH["protocol.json"])
    protocol = json.loads(lock.read_bytes())["protocol"]
    check_digest(dest / "meta.json", HASH["meta.json"])
    meta = json.loads((dest / "meta.json").read_bytes())
    if meta["protocol_sha256"] != HASH["protocol.json"]:
        raise ValueError("wrong protocol")
    for file, checksum in protocol["source"].items():
        check_digest(HERE / file, checksum)
    for file, checksum in protocol["frozen_base"].items():
        check_digest(ROOT / file, checksum)
    check_digest(BASE / "meta.json", protocol["base_meta"])
    check_digest(dest / "oof_meta.json", meta["oof_meta_sha256"])
    check_digest(dest / "train_oof.npz", protocol["train_oof_sha256"])
    labels = protocol["classes"]
    if (len(set(labels)) != 55 or labels != meta["classes"] or
            labels != json.loads((BASE / "meta.json").read_bytes())["classes"]):
        raise ValueError("changed label mapping")
    t = meta["train"]
    if (t["total"] != 42346*55 or t["errors"] != t["kept_errors"] or
            t["positive"] != t["kept_gold_positive"] or
            t["weight_sum"] != t["rows"]+(protocol["easy_denom"]-1)*t["subsampled"]):
        raise ValueError("sampling audit failed")
    for split, n in [("val", 4229), ("test", 4238)]:
        file = split+".jsonl"
        check_digest(dest / file, HASH[file])
        if meta["sha"][split] != HASH[file] or meta["splits"][split] != n:
            raise ValueError("incorrect split metadata")
        original = (BASE / file).read_bytes().splitlines()
        emitted = (dest / file).read_bytes().splitlines()
        if len(original) != n or len(emitted) != n:
            raise ValueError("mismatched row counts")
        seen = {}
        for p, q in zip(original, emitted):
            base, row = json.loads(p), json.loads(q)
            if set(row) != {"dialogue_id", "turn", "confidence"}:
                raise ValueError("unexpected data in predictions")
            d, k = row["dialogue_id"], row["turn"]
            if type(d) is not str or type(k) is not int or seen.get(d, -1) >= k:
                raise ValueError("invalid key or turn order")
            seen[d] = k
            if (d, k) != (base["dialogue_id"], base["turn"]):
                raise ValueError("changed key order")
            if (len(base["logits"]) != 55 or
                    base["slots"] != [c for c, s in zip(labels, base["logits"]) if s >= 0]):
                raise ValueError("SVM binary decision inconsistent with margin")
            c = row["confidence"]
            if type(c) is not list or len(c) != 55 or not all(
                    type(v) is float and math.isfinite(v) and 0 <= v <= 1 for v in c):
                raise ValueError("invalid slot score")
        if len(seen) != 500:
            raise ValueError("incorrect dialogue count")
        print("PASS", split, n, "turns", n*55, "scores", HASH[file])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--outdir", type=Path, default=OUT)
    audit(parser.parse_args().outdir)
