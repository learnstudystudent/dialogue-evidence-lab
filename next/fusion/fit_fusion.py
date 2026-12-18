"""Pooled, fixed-parameter training. Only train labels and unlabeled validation features enter."""
from __future__ import annotations

import os
os.environ["OMP_NUM_THREADS"]="6"
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["MKL_NUM_THREADS"]="1"
import argparse
import gc
from hashlib import sha256
import json
from time import perf_counter

import numpy as np
import sklearn
from threadpoolctl import threadpool_limits

from fusion_data import CACHE,DECISION,checked
from fit import newmodel,weights

ARMS=("X","S","C")


def columns(arm):
    return 79 if arm=="C" else 113


def pool(arm):
    return "S" if arm=="S" else "X"


def train_matrix(arm,target):
    paths=[CACHE/f"train_{i}_{pool(arm)}.npz" for i in range(4)]
    labels=[]
    for p in paths:
        with np.load(p,allow_pickle=False) as f:
            labels.append(f[target+"y"])
    y=np.concatenate(labels)
    assert y.dtype==np.bool_
    original=json.loads((DECISION/".cache/fit.json").read_text(encoding="utf8"))
    assert original["numpy"]==np.__version__ and original["sklearn"]==sklearn.__version__
    if arm=="S":
        ref=original["folds"]["all"][target]
        assert (len(y),int(y.sum()))==(ref["samples"],ref["positive"])
    x=np.empty((len(y),columns(arm)),dtype=np.float32)
    offset=0
    for i,p in enumerate(paths):
        with np.load(p,allow_pickle=False) as f:
            block=f[target+"x"]
            assert len(block)==len(labels[i]) and block.shape[1]==113
            x[offset:offset+len(block)]=block[:,:columns(arm)]
            offset+=len(block)
            del block
    assert offset==len(y) and np.isfinite(x).all()
    return x,y


def train(arm):
    checked()
    start=perf_counter()
    log={"numpy":np.__version__,"sklearn":sklearn.__version__,"version":arm,
         "pool":pool(arm),"features":columns(arm),"training_folds":[0,1,2,3],"models":{}}
    for target,inv in (("g",8),("i",4)):
        x,y=train_matrix(arm,target)
        note={"n":len(y),"positive":int(y.sum()),"labels_sha256":sha256(y.tobytes()).hexdigest(),
              "retained_negative_rate":1/inv,"score_sha256":{}}
        print("fit",arm,target,x.shape,"positive",note["positive"],flush=True)
        with threadpool_limits(limits=6,user_api="openmp"):
            model=newmodel().fit(x,y)
            assert model.n_iter_==80 and model.n_features_in_==columns(arm)
            del x,y
            gc.collect()
            for fold in range(4):
                # np.load accesses only x from this file. Grid labels and metadata stay unread.
                with np.load(CACHE/f"validation_{fold}_{pool(arm)}.npz",allow_pickle=False) as f:
                    v=f["x"][:,:columns(arm)]
                if target=="i":
                    v=v[v[:,0]==1]
                scores=weights(model,np.ascontiguousarray(v),inv)
                assert (scores>=0).all() and (scores<=10**9).all()
                np.save(CACHE/f"score_{arm}_{fold}_{target}.npy",scores,allow_pickle=False)
                note["score_sha256"][str(fold)]=sha256(scores.astype("<i8").tobytes()).hexdigest()
                del v,scores
        log["models"][target]=note
        del model
        gc.collect()
        print("scored",arm,target,round(perf_counter()-start,1),"s",flush=True)
    (CACHE/f"fit_{arm}.json").write_text(json.dumps(log,indent=2)+"\n",encoding="utf8")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arm",choices=(*ARMS,"all"),default="all")
    args=parser.parse_args()
    for arm in ARMS:
        if args.arm in (arm,"all"):
            train(arm)
