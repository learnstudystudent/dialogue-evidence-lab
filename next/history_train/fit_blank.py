"""Re-train and grade only the joint group models, holding the answer-free inputs fixed."""
from __future__ import annotations

from prepare_blank import HERE,ROOT,CACHE,input_ready
from fit import weights,newmodel
from trees import Ensemble,CACHE as TREES
from packing import solve
from evaluate import ci_table
from hashlib import sha256
import argparse
import gc
import json
from time import perf_counter
import numpy as np

LABELS = ("old.O","old.X","new.O","new.X")
CONTRASTS = ((3,1),(2,0),(3,2),(1,0))


def load(split,f,method):
    spec = json.loads((CACHE/f"{split}_{f}.json").read_text(encoding="utf8"))[method]
    with np.load(CACHE/f"{split}_{f}_{method}.npz",allow_pickle=False) as z:
        vals = {k:z[k] for k in z.files}
    for key,val in vals.items():
        assert sha256(val.tobytes()).hexdigest()==spec[key+"_hash"]
    return vals


def decode(meta,grid,scores):
    a = b = 0
    result = []
    for d,overlap,gold,limit,n in meta:
        block = grid[a:a+n]
        runs,cost = block[:,0],block[:,1]
        m = int(runs.sum())
        weights = np.zeros((n,3),dtype=np.int64)
        weights[runs[:,None]>np.arange(3)] = scores[b:b+m]
        row = []
        for cap in (None,int(limit)):
            picks,_ = solve(weights,cost,10,cap)
            hit = int(block[picks,2].sum()==gold)
            row.append([hit,len(picks),int(cost[picks].sum())])
        result.append(row)
        a += n
        b += m
    assert a==len(grid) and b==len(scores)
    values = np.asarray(result)
    assert values.shape==(len(meta),2,3)
    assert np.all(values[:,1,2]<=meta[:,3]) and (values[:,:,1]<=10).all()
    return values


def validation(arm,forest=None):
    metas,records,folds,digests = [],[],[],[]
    old = Ensemble(TREES/("lexical_g.npz" if arm=="O" else "fusion_g.npz")) if forest is None else None
    for f in range(4):
        t = load("validation",f,arm)
        p = old.score(t["x"]) if forest is None else weights(forest,t["x"],8)
        digests.append(sha256(p.astype("<i8").tobytes()).hexdigest())
        records.append(decode(t["meta"],t["grid"],p))
        metas.append(t["meta"][:,:4])
        folds.append(np.full(len(t["meta"]),f,dtype=np.int64))
        del t
    return np.concatenate(metas),np.concatenate(records),np.concatenate(folds),digests


def train(arm):
    xx,yy = [],[]
    for f in range(4):
        row = load("train",f,arm)
        xx.append(row["x"])
        yy.append(row["y"])
    x,y = np.concatenate(xx),np.concatenate(yy)
    del xx,yy,row
    assert x.shape[1]==(79 if arm=="O" else 113)
    assert len(y)==len(x) and y.dtype==np.bool_
    model = newmodel().fit(x,y)
    assert model.n_iter_==80
    return model,dict(samples=len(y),positive=int(y.sum()),columns=x.shape[1])


def tables(meta,records,folds,names):
    y = np.stack(records,axis=1)
    assert y.shape==(3766,4,2,3)
    details = {}
    slices = [("all",np.ones(len(y),dtype=bool)),("same_doc",meta[:,1]==1),("switched",meta[:,1]==0)]
    slices.extend((d,folds==f) for f,d in enumerate(names))
    assert len(set(meta[:,0]))==661 and int((meta[:,1]==0).sum())==898
    for j,name in enumerate(("ten","shared_blank_F")):
        details[name] = {}
        for group,mask in slices:
            raw = y[mask,:,j,:]
            out = details[name][group] = dict(n=int(mask.sum()),dialogs=len(set(meta[mask,0])),
                                               comparisons={})
            for k,key in enumerate(("hits","segments","words")):
                out[key] = dict(zip(LABELS,map(int,raw[:,:,k].sum(axis=0))))
            dif = np.column_stack([raw[:,i,0]-raw[:,h,0] for i,h in CONTRASTS])
            ci = ci_table(dif,meta[mask,0])
            for p,(i,h) in enumerate(CONTRASTS):
                d = dif[:,p]
                out["comparisons"][LABELS[i]+"-"+LABELS[h]] = dict(win=int((d>0).sum()),
                    loss=int((d<0).sum()),pp=round(100*float(d.mean()),6),net=int(d.sum()),ci_dialogue=ci[p])
    return details


def run():
    input_ready()
    start = perf_counter()
    seen = json.loads((ROOT/"history_stress/results.json").read_text(encoding="utf8"))
    facts = {name:[json.loads((CACHE/f"{name}_{i}.json").read_text(encoding="utf8"))
                   for i in range(4)] for name in ("train","validation")}
    assert sum(row["O"]["n"] for row in facts["train"])==19332
    names = [s["name"] for s in facts["validation"]]
    records,meta,folds = [],None,None
    output = dict(saved_inputs=facts,refits={},signatures={})
    for kind in ("old","new"):
        for arm in ("O","X"):
            if kind=="new":
                model,output["refits"][arm] = train(arm)
            else:
                model = None
            m,r,fold,sig = validation(arm,model)
            if meta is None:
                meta,folds = m,fold
            assert np.array_equal(meta,m) and np.array_equal(fold,folds)
            if kind=="old":
                for j,b in enumerate(("ten","shared_blank_F")):
                    for k,c in enumerate(("hits","segments","words")):
                        expected = seen["by_budget"][b]["all"][c]["blank."+arm]
                        assert int(r[:,j,k].sum())==expected,(j,k,int(r[:,j,k].sum()),expected)
                assert int(meta[:,3].sum())==seen["own_cap_sum"]["blank."+arm]
            output["signatures"][kind+"."+arm] = sig
            records.append(r)
            print(kind,arm,r[:,:,0].sum(axis=0).tolist(),round(perf_counter()-start,1),"s",flush=True)
            del model
            gc.collect()
    output["by_budget"] = tables(meta,records,folds,names)
    for b,rows in output["by_budget"].items():
        for key,rec in rows.items():
            orig = seen["by_budget"][b][key]
            for arm in ("O","X"):
                for c in ("hits","segments","words"):
                    assert rec[c]["old."+arm]==orig[c]["blank."+arm]
            if key in ("all","same_doc","switched"):
                assert rec["comparisons"]["old.X-old.O"]==orig["comparisons"]["blank.X-blank.O"]
    return output


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    p = argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args = p.parse_args()
    data = run()
    out = HERE/"results.json"
    if args.write:
        out.write_bytes((json.dumps(data,indent=2)+"\n").encode())
    else:
        assert data==json.loads(out.read_text(encoding="utf8"))
    print("PASS",data["by_budget"]["shared_blank_F"]["all"]["comparisons"])

