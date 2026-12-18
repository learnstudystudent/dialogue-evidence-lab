"""Pinned public InSCIt train sources. All files stay below confirm/.cache."""
from __future__ import annotations

import argparse
from hashlib import md5,sha256
import importlib.util
import json
from pathlib import Path
import sys
from urllib.request import urlopen

BASE = Path(__file__).resolve().parent
ROOT = BASE.parent
CACHE = BASE/".cache"
URL = {
    "train.json": (
        "https://raw.githubusercontent.com/ellenmellon/INSCIT/2319fb85932b9528a13417223ffc6fc629ae8087/data/train.json",
        11307770, "7c634ec45b8026e095b5fb8ed74147c4567e9474596ec4ed3866eec2434d1085"),
    "bm25_train.json": (
        "https://zenodo.org/records/6983918/files/bm25_train.json?download=1",
        152808324, "be84271c045c7fcf789addf39127a1884a9dcbc6659bb742b1e229784040d9e1")
}


def load_module(relative):
    name = "_confirm_"+relative.replace("/", "_").replace(".", "_")
    spec = importlib.util.spec_from_file_location(name, ROOT/relative)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


source = load_module("fresh/source.py")


def read(name,download=False):
    url,n,key = URL[name]
    path = CACHE/name
    if path.is_file():
        raw = path.read_bytes()
    elif download:
        with urlopen(url,timeout=300) as conn:
            raw = conn.read(n+1)
    else:
        raise FileNotFoundError("Use next/confirm/inputs.py --download first")
    if len(raw)!=n or sha256(raw).hexdigest()!=key:
        raise ValueError("Source mismatch: "+name)
    if name=="bm25_train.json" and md5(raw).hexdigest()!="e6556123feeff7203897aa465261e2ea":
        raise ValueError("Zenodo MD5 mismatch")
    if not path.exists():
        CACHE.mkdir(parents=True,exist_ok=True)
        path.write_bytes(raw)
    return json.loads(raw)


def visible():
    contexts = source.contexts(read("train.json"))
    rows = read("bm25_train.json")
    catalog,first = source.library(rows,contexts)
    assert len(contexts)==1443 and len(catalog)==62532
    initial = {key:value for key,value in catalog.items() if first[key]==1}
    assert len(initial)==24585
    return contexts,initial


def inspect(download=False):
    t = read("train.json",download)
    b = read("bm25_train.json",download)
    meta = source.inspect(t,b)
    assert meta==dict(dialogues=250,turns=1443,nonfirst=1193,scored_nonfirst=1168,
                      max_turn=7,first_passages=24585,all_passages=62532,articles=38142,
                      shared_annotations=2998,reference_ids=2823,annotated_dialogues=249)
    return meta


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--download",action="store_true")
    parser.add_argument("--compare-dev",action="store_true")
    args = parser.parse_args()
    print(inspect(args.download))
    if args.compare_dev:
        train = read("train.json")
        dev = source.verified("dev.json",download=False)
        assert set(train).isdisjoint(dev)
        assert set(source.contexts(train).values()).isdisjoint(source.contexts(dev).values())
        print("PASS train and dev conversation IDs and literal complete prefixes are disjoint")
