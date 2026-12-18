"""Read-only checks. No source dialogue or held-out annotation is opened."""
from pathlib import Path
from collections import defaultdict
from hashlib import sha256
import argparse
import json
import math

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / "experiments" / "baselines"
PINS = dict(protocol="641a5acfee7218f05b00ff9e3b656fc101e65c96e201456bd6d6998472a50c79",
            retry_protocol="a40d2385e2e7d613a623b6a313d679f2de59d2fd6c3c3e16ca08e44a881e2e0f",
            meta="0456e243bf0d806ac46fb15af692e320caa69821a42d8fc6d4307e3bdf6a8d0f")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check(file, checksum):
    require(sha256(file.read_bytes()).hexdigest() == checksum, "hash mismatch " + str(file))


def main(out):
    for name, value in PINS.items():
        check((out if name=="meta" else HERE) / (name+".json"), value)
    meta = json.loads((out / "meta.json").read_bytes())
    locked = json.loads((HERE / "protocol.json").read_bytes())["protocol"]
    revision = json.loads((HERE / "retry_protocol.json").read_bytes())["protocol"]
    for path, value in locked["inputs"].items():
        check(ROOT / path, value)
    check(HERE / "retry.py", revision["source"])
    require(revision["logistic"] == dict(locked["logistic"], solver="newton-cg"), "unexpected revision")
    for name, corpus in meta["corpora"].items():
        source = ROOT / "experiments" / ("requests" if name=="crosswoz" else "multiwoz")
        parent = ROOT / "experiments" / ("slots" if name=="crosswoz" else "multiwoz")
        original = json.loads((parent / "meta.json").read_bytes())
        p = len(corpus["classes"])
        require(corpus["classes"] == original["classes"], "label order changed")
        require(corpus["logistic"]["sampling_sha256"] == original["train"]["selected_sha256"],
                "training sample changed")
        require(sum(n for _, _, n, _ in corpus["iso_group_stats"]) == original["train"]["total"],
                "missing isotonic data")
        require(sum(e for _, _, _, e in corpus["iso_group_stats"]) == original["train"]["errors"],
                "wrong training target")
        by_group = defaultdict(list)
        for split in locked["splits"][name]:
            filename = split + ".jsonl"
            check(out / name / filename, corpus["sha"][split])
            p0 = (source / filename).read_bytes().splitlines()
            p1 = (out / name / filename).read_bytes().splitlines()
            require(len(p0) == len(p1) == corpus["turns"][split], "length mismatch")
            seen = set()
            for s, t in zip(p0, p1):
                a, b = json.loads(s), json.loads(t)
                require(set(b)=={"dialogue_id", "turn", "iso", "logistic"}, "output schema")
                key = b["dialogue_id"], b["turn"]
                require(type(key[0]) is str and type(key[1]) is int, "invalid key")
                require(key == (a["dialogue_id"], a["turn"]) and key not in seen, "record alignment")
                seen.add(key)
                for field in ("iso", "logistic"):
                    v = b[field]
                    require(isinstance(v, list) and len(v)==p and all(
                        type(x) is float and math.isfinite(x) and 0 <= x <= 1 for x in v), "probability")
                require(len(a["logits"]) == p, "margin dimension")
                for j, x in enumerate(a["logits"]):
                    by_group[j, x >= 0].append((abs(x), b["iso"][j]))
            print("PASS", name, split, len(seen), "turns", len(seen)*p, "slots per method")
        for pairs in by_group.values():
            pairs.sort()
            for (a, x), (b, y) in zip(pairs, pairs[1:]):
                require(x <= y and (a != b or x == y), "inconsistent monotone mapping")
        print("PASS", name, "within-group monotonicity and tied margin consistency")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--outdir", type=Path, default=OUT)
    main(parser.parse_args().outdir)
