"""Offline audit. Optionally replay locally without touching the original predictions."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FIXED = ("char", "bge_small", "bge_large", "qwen")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(valid, *data):
    if not valid:
        raise ValueError(data)


def read(path):
    return [json.loads(s) for s in path.read_text("utf-8-sig").splitlines() if s]


def verify(src, model):
    output = HERE / f"{model}.jsonl"
    manifest = json.loads(output.with_suffix(".meta.json").read_text(encoding="utf8"))
    check(digest(src) == manifest["input_sha256"], model, "input changed")
    check(digest(output) == manifest["predictions_sha256"], model, "output changed")
    for fname, val in manifest["code_sha256"].items():
        check(digest(HERE/fname) == val, model, "source changed", fname)
    ids, rows = [r["id"] for r in read(src)], read(output)
    check(len(ids) == len(set(ids)) == manifest["n"], model, "input identifiers")
    check(ids == [r["id"] for r in rows], model, "identifier alignment")
    for row in rows:
        scores = row["label_logits"] if model=="qwen" else row["raw"]
        check(set(scores) == {"D","F","?"} and all(map(math.isfinite, scores.values())),
              model, "scores")
        best = max(scores, key=scores.get)
        if model == "qwen":
            check(best == row["pred_restricted"], model, "label ranking")
            raw = row["raw"].strip().replace("？","?")
            check(raw == row["pred"], model, "strict mode format")
            emitted = row["direct_raw"].strip().replace("？","?")
            check(emitted == "?" and row["direct"] == "?" or int(emitted)==row["direct"],
                  model,"strict direct format")
        else:
            check(best == row["pred"], model,"decision")
    return rows


if __name__=="__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--inputs", type=Path, default=HERE.parent/"phase2"/"holdout_inputs.jsonl")
    p.add_argument("--rerun", action="store_true")
    p.add_argument("--bge-cache", type=Path)
    p.add_argument("--device", choices=("cuda","cpu"), default="cuda")
    args=p.parse_args()
    for name in FIXED:
        archived = verify(args.inputs, name)
        print("PASS", name, "source, inputs, raw predictions", len(archived), flush=True)
        if args.rerun:
            with TemporaryDirectory(dir=HERE) as folder:
                dest = Path(folder)/f"{name}.jsonl"
                cmd = [sys.executable,"-B",str(HERE/"predict.py"),"--inputs",str(args.inputs),
                       "--out",str(dest),"--model",name,"--device",args.device]
                if args.bge_cache and name.startswith("bge_"):
                    cmd.extend(("--weights",str(args.bge_cache)))
                subprocess.run(cmd, check=True)
                regenerated = read(dest)
                keys = ["id","pred"]+ (["raw","direct_raw","pred_restricted","direct"] if name=="qwen" else [])
                check(len(archived) == len(regenerated) and
                      all(a[k]==b[k] for a,b in zip(archived,regenerated) for k in keys),
                      name, "predictions changed")
                print("PASS", name, "replay. All score bytes identical:", archived==regenerated, flush=True)
