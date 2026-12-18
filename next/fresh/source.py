"""Validate the two public files independently. No models, predictions or scoring."""
from __future__ import annotations
import ast
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
CACHE = HERE / ".cache"
ROOT = HERE.parent
REMOTE = {
    "dev.json": ("https://raw.githubusercontent.com/ellenmellon/INSCIT/2319fb85932b9528a13417223ffc6fc629ae8087/data/dev.json",
                 4176926,"00d8760bbf42637a8628d52af88f32441b3d4cea32e0fe26d5c9dbe7e1aa4243"),
    "bm25_dev.json": ("https://zenodo.org/records/6983918/files/bm25_dev.json?download=1",
                      54960805,"5b47ce8a2ef03f03d6aeaea24b6c74ed8902a42ccc6fbaea18fedec4aa84e3c2")
}


def verified(name,download=False):
    url,size,sha = REMOTE[name]
    p = CACHE/name
    if p.is_file():
        raw = p.read_bytes()
    elif download:
        with urlopen(url,timeout=180) as response:
            raw = response.read(size+1)
    else:
        raise FileNotFoundError("Run source.py --download first for "+name)
    if len(raw)!=size or sha256(raw).hexdigest()!=sha:
        raise ValueError("Unrecognized bytes for "+name)
    if not p.exists():
        CACHE.mkdir(exist_ok=True)
        p.write_bytes(raw)
    return json.loads(raw)


def order(pid):
    a,i = pid.rsplit(":",1)
    assert a and str(int(i))==i
    return a,int(i)


def contexts(dev):
    items = {}
    for cid,conversation in dev.items():
        past = ()
        for turn,entry in enumerate(conversation["turns"],1):
            current = tuple(entry["context"])
            assert len(current)==turn*2-1 and current[:-2]==past
            assert all(type(s) is str and s.strip() for s in current)
            items[cid,turn] = current
            past = current
    return items


def library(raw,visible):
    """Only consume the public catalogue fields. Never consult answer metadata."""
    source,first,seen = {},{},set()
    for record in raw:
        turn = int(record["turn_id"])
        key = record["conv_id"],turn
        assert key not in seen and " [SEP] ".join(visible[key])==record["question"]
        seen.add(key)
        assert len(record["ctxs"])==100
        for p in record["ctxs"]:
            pid = p["id"]
            title = p["title"].split(" [SEP] ")
            assert title[0]==order(pid)[0]
            text = ast.literal_eval(p["text"])
            assert type(text) is str and text.strip() and "\0" not in text
            row = (" ".join(title),text)
            assert row==source.setdefault(pid,row)
            first[pid] = min(first.get(pid,turn),turn)
    assert seen==set(visible)
    return source,first


def inspect(dev,raw):
    visible = contexts(dev)
    source,first = library(raw,visible)
    refs,shared = {},0
    nonfirst_with_evidence = []
    for cid,conversation in dev.items():
        for i,turn in enumerate(conversation["turns"],1):
            if i>1 and any(a["evidence"] for a in turn["labels"]):
                nonfirst_with_evidence.append((cid,i))
            for label in turn["labels"]:
                for p in label["evidence"]:
                    pid,text = p["passage_id"],p["passage_text"]
                    assert text and text==refs.setdefault(pid,text)
                    if pid in source:
                        assert source[pid][1]==text
                        shared+=1
    return dict(dialogues=len(dev),turns=len(visible),nonfirst=len(visible)-len(dev),
                scored_nonfirst=len(nonfirst_with_evidence),max_turn=max(i for _,i in visible),
                first_passages=sum(i==1 for i in first.values()),all_passages=len(source),
                articles=len(set(order(pid)[0] for pid in source)),shared_annotations=shared,
                reference_ids=len(refs),annotated_dialogues=len(set(cid for cid,_ in nonfirst_with_evidence)))


if __name__=="__main__":
    import argparse
    if not __debug__:
        raise RuntimeError("assertions required")
    parser=argparse.ArgumentParser()
    parser.add_argument("--download",action="store_true")
    args=parser.parse_args()
    print(inspect(*(verified(n,args.download) for n in REMOTE)))
