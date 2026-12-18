"""Publicly reproducible counts on pre-existing evidence annotations."""
from __future__ import annotations

import argparse
from collections import Counter,defaultdict
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from io import BytesIO
import importlib.util
import json
from math import factorial
from pathlib import Path
import sys
import tarfile
from urllib.request import urlopen

from codec import Code, explicit

HERE = Path(__file__).resolve().parent
DATA = HERE/".cache"/"scifact.jsonl"
SCI = "https://scifact.s3-us-west-2.amazonaws.com/release/latest/data.tar.gz"
ARCHIVE = "11c621288d41ac144d29b13b0f8503b3820b7d6e8b1f6ff24dff335c196d76be"
DIGEST = "86f0435d08fdb65d1aa41d1472684f57e6e71930626497bdf4d7a9ec1a632217"


def module(name):
    path = HERE.parent/name/"run.py"
    spec = importlib.util.spec_from_file_location("_src_"+name,path)
    obj = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = obj
    spec.loader.exec_module(obj)
    return obj


def scifact(download):
    other = HERE.parents[1]/"frontiers/transfer/.cache/scifact.jsonl"
    if DATA.is_file() or other.is_file():
        raw = (DATA if DATA.is_file() else other).read_bytes()
    elif download:
        with urlopen(SCI,timeout=90) as f:
            buf = f.read(25_000_000)
        assert sha256(buf).hexdigest()==ARCHIVE
        with tarfile.open(fileobj=BytesIO(buf),mode="r:gz") as tf:
            raw = tf.extractfile("data/claims_dev.jsonl").read(200_000)
        assert sha256(raw).hexdigest()==DIGEST
        DATA.parent.mkdir(exist_ok=True)
        DATA.write_bytes(raw)
    else:
        raise FileNotFoundError("pass --download to fetch the pinned SciFact archive")
    assert sha256(raw).hexdigest()==DIGEST
    for b in raw.splitlines():
        for gs in json.loads(b)["evidence"].values():
            assert len({g["label"] for g in gs})==1
            yield "scifact",tuple(tuple(g["sentences"]) for g in gs),None,False


def corpora(download):
    yield from scifact(download)
    qs = module("qasper")
    for r in qs.iter_cases():
        yield "qasper_"+r["cohort"],r["groups"],r["lengths"],r["workers"]>=2
    qa = module("quac")
    ps = [(qa.body(p["context"]),a["title"],a["section_title"],p["qas"])
          for a in qa.load_data(offline=True) for p in a["paragraphs"]]
    index = qa.Index(ps,False)
    for doc,_,_,qas in ps:
        for t in qas[1:]:
            locs = [index.locate(doc,r)[0] for r in t["answers"]]
            groups = tuple(tuple(info[0]) for info in locs if info)
            if groups:
                yield "quac",groups,None,False


@lru_cache(maxsize=None)
def permuted(n,family):
    """Exact number of permutations in which all specified groups are contiguous."""
    full = (1<<n)-1
    nontrivial = [g for g in family if 1<g.bit_count()<n]
    if not nontrivial:
        return Fraction(1)
    @lru_cache(maxsize=None)
    def visit(used):
        if used==full:
            return 1
        choices = full^used
        for group in nontrivial:
            if group&used and group&used!=group:
                choices &= group
        ways = 0
        while choices:
            bit = choices&-choices
            ways += visit(used|bit)
            choices ^= bit
        return ways
    return Fraction(visit(0),factorial(n))


def key(g):
    return sum(1<<j for j in g)


def compute(download=False):
    result = defaultdict(lambda:defaultdict(lambda:defaultdict(Counter)))
    counts = Counter()
    checks = queries = 0
    for tag,gs,word,workers in corpora(download):
        counts[tag] += 1
        u = sorted(set().union(*gs))
        n = len(u)
        assert 1<=n<=12
        renumber = {x:i for i,x in enumerate(u)}
        f = tuple(frozenset(renumber[x] for x in g) for g in gs)
        masks = [key(g) for g in f]
        truth = [any(g&x==g for g in masks) for x in range(1<<n)]
        options = [(name,[1]*n,k,None) for name,k in [
            ("all",None),("k1",1),("k2",2),("k3",3),("k5",5),("k10",10)]]
        if word is not None:
            options.append(("k5_words256",[word[x] for x in u],5,256))
        for name,cost,k,b in options:
            dense,physical = Code(cost,k,b),Code(cost,k,b,u)
            v = dense.visible(f)
            bits = dense.pack(f)
            marks = physical.pack(f)
            assert dense.unpack(bits)==physical.unpack(marks)==v
            dense_ok,phys_ok = int(bits[0]=="0"),int(marks[0]=="0")
            assert phys_ok<=dense_ok
            reps = tuple(key(g) for g in v)
            for x in range(1<<n):
                if k is not None and x.bit_count()>k:
                    continue
                if b is not None and sum(cost[i] for i in range(n) if x>>i&1)>b:
                    continue
                assert truth[x]==any(g&x==g for g in reps)
                queries += 1
            checks += 1
            fields = dict(questions=1,items=n,dense=dense_ok,physical=phys_ok,constant_false=int(not v),
                explicit=len(explicit(v,n)),endpoint=2*n,dense_rank_if_supported=dense_ok*dense.width,
                physical_rank_if_supported=phys_ok*physical.width,dense_with_fallback=len(bits),
                physical_with_fallback=len(marks),mode_flag=1,
                always_one_group_mask=n,always_two_masks=2*n,
                explicit_when_dense=dense_ok*len(explicit(v,n)),
                explicit_when_physical=phys_ok*len(explicit(v,n)),
                endpoint_when_dense=dense_ok*2*n,endpoint_when_physical=phys_ok*2*n,
                shuffled_dense=permuted(n,reps))
            slices = ["all"]
            if v:
                slices.append("nonconstant")
            if n>=3:
                slices.append("n3")
                if workers:
                    slices.append("n3_multiple_workers")
            if workers:
                slices.append("multiple_workers")
            if len(v)>=2:
                slices.append("two_or_more_visible")
                if n>=3:
                    slices.append("n3_two_or_more_visible")
            if any(1<len(g)<n for g in v):
                slices.append("genuinely_order_sensitive")
            for label in slices:
                result[tag][name][label].update(fields)
    assert counts==Counter(dict(scifact=209,quac=4935,qasper_strict=267,qasper_mixed=354))
    for corpus in result.values():
        for budget in corpus.values():
            for c in budget.values():
                f = c.pop("shuffled_dense")
                c["expected_shuffled_count"] = round(float(f),6)
                c["expected_shuffled_fraction"] = str(f/c["questions"])
    return dict(questions=counts,checks=checks,queries=queries,corpora=result)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    p = argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    p.add_argument("--download",action="store_true")
    args = p.parse_args()
    results = compute(args.download)
    path = HERE/"results.json"
    if args.write:
        path.write_bytes((json.dumps(results,indent=2)+"\n").encode())
    else:
        assert json.loads(path.read_text(encoding="utf8"))==results
    print("PASS",results["questions"],results["checks"],results["queries"])
