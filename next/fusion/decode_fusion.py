"""Decode verified nonnegative scores under exactly the two budgets in the original experiment."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from time import perf_counter

import numpy as np

from fusion_data import CACHE,DECISION,checked
from evaluate import decode


def arrays(variant,fold):
    old=variant=="O"
    kind="S" if variant in ("S","O") else "X"
    with np.load(CACHE/f"validation_{fold}_{kind}.npz",allow_pickle=False) as table:
        meta,grid=table["meta"],table["grid"]
    if old:
        root=DECISION/".cache"
        label="all"
        fit=json.loads((root/"fit.json").read_text(encoding="utf8"))
        hashes={tag:fit["folds"]["all"]["scores"][str(fold)+tag] for tag in ("g","i")}
    else:
        root=CACHE
        label=variant
        fit=json.loads((root/f"fit_{label}.json").read_text(encoding="utf8"))
        hashes={tag:fit["models"][tag]["score_sha256"][str(fold)] for tag in ("g","i")}
    scores=[]
    for tag,digest in hashes.items():
        x=np.load(root/f"score_{label}_{fold}_{tag}.npy",allow_pickle=False)
        assert sha256(x.astype("<i8").tobytes()).hexdigest()==digest
        scores.append(x)
    return meta,grid,scores


def run(variant,check):
    start=perf_counter()
    total=np.zeros(8,dtype=np.int64)
    for fold in range(4):
        meta,grid,(g,i)=arrays(variant,fold)
        y,spend,count=decode(g,i,grid,meta)
        assert y.shape==spend.shape==count.shape==(len(meta),8)
        assert (spend[:,4:]<=meta[:,[6]]).all() and (count<=10).all()
        assert (y<=meta[:,[4]]).all()
        assert (y[:,4:]<=(meta[:,[5]]<=meta[:,[6]])).all()
        path=CACHE/f"decoded_{variant}_{fold}.npz"
        if variant=="O" or check:
            compare=DECISION/f".cache/decoded_all_{fold}.npz" if variant=="O" else path
            with np.load(compare,allow_pickle=False) as ref:
                for key,val in (("y",y),("spend",spend),("count",count)):
                    assert np.array_equal(ref[key],val)
        if not check:
            np.savez(path,y=y,spend=spend,count=count)
        total+=y.sum(axis=0)
        print("decoded",variant,fold,round(perf_counter()-start,1),"s",flush=True)
    if variant=="O":
        assert total.tolist()==[1852,1798,1829,1803,1817,1770,1790,1755]
    print(variant,"D/I/M/G ten, capped",total.tolist(),flush=True)


if __name__=="__main__":
    checked()
    parser=argparse.ArgumentParser()
    parser.add_argument("--arm",choices=("O","S","C","X","all"),default="all")
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    for arm in ("O","X","S","C"):
        if args.arm in ("all",arm):
            run(arm,args.check)
