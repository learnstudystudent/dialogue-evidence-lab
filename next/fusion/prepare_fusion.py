"""Build frozen semantic augmentation for MD2D. Both pools see the same visible prefix."""
from __future__ import annotations

import argparse
from collections import defaultdict
import gc
import hashlib
import json
from time import perf_counter

import numpy as np

from features import Context
from fusion_data import CACHE,DECISION,DENSE,checked,dense_stream,input_streams,load_index,md
from prepare import ground


def initialize(fold):
    return {"table":defaultdict(list),"rng":np.random.default_rng(md.SEED+fold)}


def append(record,source,chatid,cluster,train):
    pred,labels,member,overlap,docgroup,gold,valid,words=source
    x=pred["x"]
    single=pred["rows"][:,0]==pred["rows"][:,1]
    assert int(single.sum())==len(member)
    table=record["table"]
    table["meta"].append([chatid,cluster,overlap,len(gold),valid,words,pred["cap"],len(member),
                          int(labels.sum()),len(docgroup)])
    if train:
        rng=record["rng"]
        keep=labels | (rng.random(len(labels))<.125)
        table["gx"].append(x[keep])
        table["gy"].append(labels[keep])
        keepi=(member>0)|(rng.random(len(member))<.25)
        table["ix"].append(x[single][keepi])
        table["iy"].append(member[keepi]>0)
    else:
        table["x"].append(x)
        table["grid"].append(np.column_stack((pred["run"],record["index"].words[pred["ids"]],member)))
        table["ids"].append(pred["ids"])
        table["base"].append([int(gold.issubset(row)) for row in pred["selected"]])
        table["costs"].append([sum(int(record["index"].words[i]) for i in row) for row in pred["selected"]])


def compare_original(table,split,fold):
    train=split=="train"
    report={}
    with np.load(DECISION/f".cache/{split}_{fold}.npz",allow_pickle=False) as old:
        exact=("gy","iy") if train else ("meta","grid","base","costs")
        numerical=("gx","ix") if train else ("x",)
        for k in exact:
            if not np.array_equal(table[k],old[k]):
                raise AssertionError(f"Original {k} differs for {split} {fold}")
        for k in numerical:
            x=table[k][:,:79]
            y=old[k]
            assert x.shape==y.shape
            maximum=0.
            for lo in range(0,len(x),4096):
                a,b=x[lo:lo+4096],y[lo:lo+4096]
                maximum=max(maximum,float(np.abs(a-b).max(initial=0)))
                if not np.allclose(a,b,atol=1e-6,rtol=1e-6):
                    raise AssertionError("Original 79 features no longer align")
            # If wider cumulative sums differed only at a rounding bit, reuse the original bits.
            x[:]=y
            report[k]={"rows":len(x),"max_abs_before_copy":maximum,
                       "original_79_sha256":hashlib.sha256(y.tobytes()).hexdigest()}
    return report


def summarize(meta):
    possible=(meta[:,3]<=10)&(meta[:,5]<=meta[:,6])
    return {"n":len(meta),"mean_pool_size":round(float(meta[:,7].mean()),6),
            "max_pool_size":int(meta[:,7].max()),"in_pool":int(meta[:,4].sum()),
            "budget_reachable":int((possible & (meta[:,4]>0)).sum()),
            "modeled":int(meta[:,8].sum()),"modeled_in_budget":int((possible & (meta[:,8]>0)).sum())}


def finish(record,split,fold,variant):
    table=record["table"]
    for k,values in table.items():
        table[k]=(np.asarray(values) if k in ("base","costs","meta") else np.concatenate(values))
    metrics=summarize(table["meta"])
    if variant=="S":
        metrics["original_verified"]=compare_original(table,split,fold)
    path=CACHE/f"{split}_{fold}_{variant}.npz"
    np.savez(path,**table)
    return table["meta"],metrics


def build(split,index,passages):
    start=perf_counter()
    train=split=="train"
    domains,dialogs,queries=input_streams(split)
    dense=dense_stream(split,queries,passages)
    if not train:
        with np.load(DENSE/".cache/rankings.npz",allow_pickle=False) as ranks:
            assert tuple(ranks["names"][2:4])==("E.A","E.B")
            old_ranks=ranks["ids"][:,2:4]
            positions=ranks["chat_turn"]
    clusters={}
    report={"split":split,"domains":domains,"folds":{}}
    records=[]
    seen=0
    counts=np.zeros(4,dtype=np.int64)
    for fold,domain in enumerate(domains):
        views=[initialize(fold),initialize(fold)]
        for v in views:
            v["index"]=index
        for d,(source,turns) in enumerate(dialogs):
            if source!=domain:
                continue
            ctx=Context(index)
            decisions=[{},{}]
            for i,t in enumerate(turns):
                user=t["role"]=="user"
                if user:
                    chat_id,turn_id,ea,eb=next(dense)
                    assert (chat_id,turn_id)==(d,i)
                    ctx.supply_semantic_queries(ea,eb)
                result=ctx.add(user,t["utterance"])
                if result is not None:
                    if not train:
                        assert tuple(positions[seen])==(d,i)
                        assert np.array_equal(ctx.semantic_top,old_ranks[seen])
                    seen+=1
                    for slot,pred in zip(decisions,result,strict=True):
                        slot[i]=pred
            # No current or historical label was used in any retrieval or feature operation above.
            original=ground(domain,turns,decisions[0],index)
            expanded=ground(domain,turns,decisions[1],index)
            for a,b in zip(original,expanded,strict=True):
                assert a[3:6]==b[3:6] and a[7]==b[7] and a[6]<=b[6]
                assert len(a[2])<=len(b[2]) and a[1].sum()<=b[1].sum()
                cluster=clusters.setdefault(a[4],len(clusters))
                append(views[0],a,d+1,cluster,train)
                append(views[1],b,d+1,cluster,train)
                counts+=np.array([int(a[5].issubset(j)) for j in a[0]["selected"][:4]])
        meta={}
        report["folds"][domain]={}
        for name,view in zip(("S","X"),views,strict=True):
            meta[name],stats=finish(view,split,fold,name)
            report["folds"][domain][name]=stats
            print(split,domain,name,{k:v for k,v in stats.items() if k!="original_verified"},
                  round(perf_counter()-start,1),"s",flush=True)
            view["table"].clear()
        assert np.array_equal(meta["S"][:,[0,1,2,3,5,6,9]],meta["X"][:,[0,1,2,3,5,6,9]])
        assert (meta["S"][:,[4,7,8]]<=meta["X"][:,[4,7,8]]).all()
        records.append(meta)
        del views
        gc.collect()
    assert next(dense,None) is None and seen==len(queries.prefixes)
    assert counts.tolist()==([1806,4309,5111,2485] if train else [310,810,963,458])
    report["prefixes"]=seen
    report["totals"]={k:summarize(np.concatenate([v[k] for v in records])) for k in ("S","X")}
    assert report["totals"]["S"]["n"]==(19332 if train else 3766)
    print(split,report["totals"],flush=True)
    (CACHE/f"build_{split}.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--split",choices=("train","validation","all"),default="all")
    args=p.parse_args()
    checked()
    idx,docs=load_index()
    for split in ("validation","train"):
        if args.split in (split,"all"):
            build(split,idx,docs)
