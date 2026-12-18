"""Prepare matched question-only training and validation features using local E5 rows."""
from __future__ import annotations

import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import sys
from time import perf_counter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CACHE = HERE/".cache"
sys.path[:0] = [str(ROOT/p) for p in ("history_stress","use","fusion","decision","dense")]
from stress_history import redact,rank_with_blank,digest
import features
from fusion_data import input_streams,load_index,load_matrix,md
from prepare import ground
import numpy as np
from threadpoolctl import threadpool_limits

LOCK = "c8962cacdc87c0e182264ffd9f31c3bf2fd5ffdc832d10c739e01f9851d4a1a4"


def user_rows(split):
    """Only the last (user) vector of each original prefix enters the new stream.

    Existing vector rows were numbered by first appearance in the corpus. The
    full text mapping is consulted solely to authenticate the cache and recover
    those user row numbers. No agent-vector contribution is returned.
    """
    domains,dialogs,queries = input_streams(split)
    name,home = (("train_utterances","fusion") if split=="train" else ("utterances","dense"))
    matrix = load_matrix(name,queries.utterances,"query",ROOT/home/".cache")
    ids = {}
    for d,t,seq in queries.prefixes:
        record = dialogs[d][1][t]
        assert record["role"]=="user" and queries.utterances[seq[-1]]==record["utterance"]
        ids[d,t] = seq[-1]
    retained = sorted(set(ids.values()))
    remap = dict(zip(retained,range(len(retained))))
    return domains,dialogs,{ij:remap[idx] for ij,idx in ids.items()},matrix[retained].astype(np.float64)


def visible_vectors(questions,d,ids,embeddings):
    h = np.zeros(embeddings.shape[1],dtype=np.float64)
    for t,q in enumerate(questions):
        h *= .5
        if q is not None:
            a = embeddings[ids[d,t]]
            h += a
            yield (d,t),a,h.copy()


def scores(redacted,ids,embeddings,passages):
    batch,xy = [],[]
    def flush():
        mat = np.asarray(batch)@passages.T
        for j,coord in enumerate(xy):
            yield coord,mat[2*j],mat[2*j+1]
    for d,items in redacted:
        for coord,a,h in visible_vectors(items,d,ids,embeddings):
            batch.extend((a,h))
            xy.append(coord)
            if len(xy)==64:
                yield from flush()
                batch.clear()
                xy.clear()
    if xy:
        yield from flush()


def build_predictions(index,stream,d,dense):
    ctx = features.Context(index)
    pairs = [{},{}]
    for i,q in enumerate(stream):
        if q is None:
            ctx.add(False,"")
            continue
        coord,ea,eb = next(dense)
        assert coord==(d,i)
        ctx.supply_semantic_queries(ea,eb)
        o,x = ctx.add(True,q)
        assert o["cap"]==x["cap"] and not ctx.r.any() and ctx.rlen==0
        assert set(o["ids"])<=set(x["ids"])
        pairs[0][i],pairs[1][i] = o,x
    return pairs


def input_ready():
    assert digest(HERE/"PROTOCOL.md")==LOCK
    CACHE.mkdir(exist_ok=True)
    features.rank = rank_with_blank


def stage(key):
    input_ready()
    split,fold = key
    start = perf_counter()
    domains,dialogs,ids,q = user_rows(split)
    name = domains[fold]
    index,passages = load_index()
    streams = [(d,redact(turns)) for d,(domain,turns) in enumerate(dialogs) if domain==name]
    dense = scores(streams,ids,q,passages)
    tables = [defaultdict(list),defaultdict(list)]
    seeds = [np.random.default_rng(md.SEED+fold) for _ in tables]
    sizes = [dict(n=0,modeled=0,in_pool=0,candidate_items=0,candidate_groups=0) for _ in tables]
    with threadpool_limits(limits=2,user_api="blas"):
        for d,stream in streams:
            # All predictions for this dialogue precede all label use.
            old,new = build_predictions(index,stream,d,dense)
            for slot,out in enumerate((old,new)):
                tab,rng,stat = tables[slot],seeds[slot],sizes[slot]
                for p,labels,member,overlap,docgroup,truth,possible,words in ground(name,dialogs[d][1],out,index):
                    x = p["x"][:, :79] if slot==0 else p["x"]
                    stat["n"] += 1
                    stat["candidate_items"] += len(member)
                    stat["candidate_groups"] += len(x)
                    stat["in_pool"] += int(possible)
                    stat["modeled"] += int(labels.sum())
                    if split=="train":
                        keep = labels | (rng.random(len(labels))<.125)
                        # Advance the original per-item thinning stream for alignment.
                        rng.random(len(member))
                        tab["x"].append(x[keep])
                        tab["y"].append(labels[keep])
                    else:
                        tab["x"].append(x)
                        tab["meta"].append([d+1,overlap,len(truth),p["cap"],len(member)])
                        tab["grid"].append(np.column_stack((p["run"],index.words[p["ids"]],member)))
    assert next(dense,None) is None and sizes[0]["n"]==sizes[1]["n"]
    for tag,tab,stat in zip("OX",tables,sizes):
        values = {k:np.asarray(v) if k=="meta" else np.concatenate(v) for k,v in tab.items()}
        assert values["x"].shape[1]==(79 if tag=="O" else 113)
        assert np.isfinite(values["x"]).all()
        if split=="train":
            assert values["y"].sum()==stat["modeled"]
        for k,v in values.items():
            stat[k+"_hash"] = sha256(v.tobytes()).hexdigest()
        stat["rows"] = len(values["x"])
        np.savez(CACHE/f"{split}_{fold}_{tag}.npz",**values)
    facts = dict(name=name,split=split,fold=fold,user_rows=len(q),O=sizes[0],X=sizes[1])
    (CACHE/f"{split}_{fold}.json").write_text(json.dumps(facts),encoding="utf8")
    print(split,fold,name,sizes[0]["n"],sizes[1]["in_pool"],round(perf_counter()-start,1),"s",flush=True)
    return facts


def prepare(split,jobs):
    keys = [(s,f) for s in ("validation","train") if split in ("both",s) for f in range(4)]
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        facts = list(pool.map(stage,keys))
    for s,n in (("validation",3766),("train",19332)):
        if split in ("both",s):
            assert sum(x["O"]["n"] for x in facts if x["split"]==s)==n


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    p = argparse.ArgumentParser()
    p.add_argument("--split",choices=("both","validation","train"),default="both")
    p.add_argument("--jobs",type=int,choices=(1,2,3,4),default=2)
    a = p.parse_args()
    prepare(a.split,a.jobs)

