"""Train each source-only fold on its three permitted domains and evaluate the held-out fold."""
from __future__ import annotations

import argparse
import gc
from hashlib import sha256
import json
from time import perf_counter

from build_inductive import CACHE,FUSION,STRICT,checked,read
from fit import newmodel,weights
from evaluate import decode
import numpy as np
import sklearn
from threadpoolctl import threadpool_limits


def load_train(held,target):
    sources=[i for i in range(4) if i!=held]
    paths=[CACHE/f"exclude_{held}_train_{i}.npz" for i in sources]
    labels=[]
    for path in paths:
        with np.load(path,allow_pickle=False) as f:
            labels.append(f[target+"y"])
    y=np.concatenate(labels)
    assert y.dtype==np.bool_ and not held in sources
    x=np.empty((len(y),113),dtype=np.float32)
    k=0
    for filename,truth in zip(paths,labels,strict=True):
        with np.load(filename,allow_pickle=False) as f:
            v=f[target+"x"]
            assert v.shape==(len(truth),113)
            x[k:k+len(v)]=v
            k+=len(v)
            del v
    assert k==len(y) and np.isfinite(x).all()
    return x,y


def fit_once(held,target):
    x,y=load_train(held,target)
    note={"samples":len(y),"positive":int(y.sum()), "dim":x.shape[1],
          "label_sha256":sha256(y.tobytes()).hexdigest()}
    print("fitting held",held,target,note["samples"],"positive",note["positive"],flush=True)
    with threadpool_limits(limits=6,user_api="openmp"):
        model=newmodel().fit(x,y)
        assert model.n_iter_==80 and model.n_features_in_==113
        del x,y
        gc.collect()
        # This full-corpus matrix enters only after fit. No validation labels are used here.
        with np.load(FUSION/f".cache/validation_{held}_X.npz",allow_pickle=False) as f:
            v=f["x"]
        if target=="i":
            v=v[v[:,0]==1]
        scores=weights(model,v,4 if target=="i" else 8)
        note["score_sha256"]=sha256(scores.astype("<i8").tobytes()).hexdigest()
        np.save(CACHE/f"score_{held}_{target}.npy",scores,allow_pickle=False)
    return note


def predict(held):
    start=perf_counter()
    source=read(CACHE/f"source_{held}.json")
    expected=read(STRICT/"results.json")["folds"][source["held_out"]]
    assert source["source_turns"]==expected["source_turns"]
    assert source["held_out"] not in source["source_turns"]
    assert source["index_size"]==expected["index_size"]
    original=read(FUSION/".cache/fit_X.json")
    assert (original["numpy"],original["sklearn"])==(np.__version__,sklearn.__version__)
    record={"held_out":source["held_out"],"numpy":np.__version__,"sklearn":sklearn.__version__,
            "source_folds":[i for i in range(4) if i!=held]}
    for target in ("g","i"):
        record[target]=fit_once(held,target)
        gc.collect()
        print(source["held_out"],target,"scored",round(perf_counter()-start,1),"seconds",flush=True)
    (CACHE/f"fit_{held}.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")


def decode_fold(held,check):
    source=read(CACHE/f"source_{held}.json")
    baseline=read(STRICT/"results.json")["folds"][source["held_out"]]
    fitted=read(CACHE/f"fit_{held}.json")
    assert fitted["source_folds"]==[i for i in range(4) if i!=held]
    assert source["held_out"]==fitted["held_out"]==baseline["held_out"]
    outputs={}
    metadatas={}
    for method,variant,folder,log in (("O","S",STRICT/".cache",baseline),("X","X",CACHE,fitted)):
        scores=[]
        for target in ("g","i"):
            score=np.load(folder/f"score_{held}_{target}.npy",allow_pickle=False)
            assert sha256(score.astype("<i8").tobytes()).hexdigest()==log[target]["score_sha256"]
            scores.append(score)
        with np.load(FUSION/f".cache/validation_{held}_{variant}.npz",allow_pickle=False) as f:
            meta,grid,ids=f["meta"],f["grid"],f["ids"]
            assert len(ids)==len(grid)==len(scores[1]) and int(grid[:,0].sum())==len(scores[0])
            assert int(meta[:,7].sum())==len(ids) and (ids>=0).all() and (ids<35659).all()
            assert (f["costs"][:,2]==meta[:,6]).all()
            metadatas[method]=meta
        y,spend,count=decode(*scores,grid,meta)
        assert (spend[:,4:]<=meta[:,[6]]).all() and (count<=10).all()
        assert (y<=meta[:,[4]]).all()
        assert (y[:,4:]<=(meta[:,[5]]<=meta[:,[6]])).all()
        outputs[method+"_hits"]=y
        outputs[method+"_words"]=spend
        outputs[method+"_segments"]=count
        print("validation",source["held_out"],method,"D/I/M/G",y[:,4:].sum(axis=0).tolist(),flush=True)
    a,b=metadatas["O"],metadatas["X"]
    assert np.array_equal(a[:,[0,1,2,3,5,6,9]],b[:,[0,1,2,3,5,6,9]])
    assert (a[:,[4,7,8]]<=b[:,[4,7,8]]).all()
    path=CACHE/f"predictions_{held}.npz"
    if check:
        with np.load(path,allow_pickle=False) as p:
            assert all(np.array_equal(x,p[k]) for k,x in outputs.items())
    else:
        np.savez(path,**outputs)


if __name__=="__main__":
    checked()
    parser=argparse.ArgumentParser()
    parser.add_argument("--held",type=int,choices=range(4))
    parser.add_argument("--check",action="store_true",help="Verify both sets of scores and redo all decoding.")
    args=parser.parse_args()
    for f in ([args.held] if args.held is not None else range(4)):
        if not args.check:
            predict(f)
        decode_fold(f,args.check)
