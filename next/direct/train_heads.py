"""Fit two scalar end-point models from single-item features only."""
import argparse
from pathlib import Path
import sys
from hashlib import sha256
from time import perf_counter
import gc
import json

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"decision"))
from fit import newmodel, weights
import numpy as np
from retrieve import CACHE as UPSTREAM, SEED, Index, data, md2d_entries,iter_prefixes
from prepare import ground

CACHE = HERE/".cache"


def prepare():
    start = perf_counter()
    domains = data("doc")["doc_data"]
    talks = data("dial_train")["dial_data"]
    index = Index(md2d_entries(domains))
    nt = ng = 0
    for f,d in enumerate(sorted(domains)):
        rng = np.random.default_rng(SEED+f)
        left,right,y,z = [],[],[],[]
        for dialog in talks[d]:
            turns = dialog["turns"]
            stream = ((t["role"]=="user",t["utterance"]) for t in turns)
            predictions = dict(iter_prefixes(index,stream))
            for p,labels,member,*_ in ground(d,turns,predictions,index):
                n = len(member)
                x = p["x"][p["x"][:,0]==1]
                assert len(x)==n
                l,r = np.zeros(n,dtype=bool),np.zeros(n,dtype=bool)
                if labels.any():
                    a,b = p["rows"][labels][0]
                    assert member[a] and member[b]
                    l[a] = True
                    r[b] = True
                    ng += 1
                sample = rng.random(n)<.25
                left.append(x[sample|l])
                right.append(x[sample|r])
                y.append(l[sample|l])
                z.append(r[sample|r])
                nt += 1
        np.savez(CACHE/f"train_{f}.npz",sx=np.concatenate(left),ex=np.concatenate(right),
                 sy=np.concatenate(y),ey=np.concatenate(z))
        del left,right,y,z
        gc.collect()
        print(d,nt,ng,round(perf_counter()-start,2),flush=True)
    assert nt==19332 and ng==12839


def fit(key):
    xx,yy = [],[]
    for f in range(4):
        with np.load(CACHE/f"train_{f}.npz",allow_pickle=False) as x:
            xx.append(x[key+"x"])
            yy.append(x[key+"y"])
    x,y = np.concatenate(xx),np.concatenate(yy)
    del xx,yy
    assert x.shape[1]==79 and (x[:,0]==1).all()
    model = newmodel().fit(x,y)
    log = dict(samples=len(y),positive=int(y.sum()),hashes={})
    for f in range(4):
        with np.load(UPSTREAM/f"validation_{f}.npz",allow_pickle=False) as z:
            a = z["x"]
        pred = weights(model,a[a[:,0]==1],4)
        log["hashes"][str(f)] = sha256(pred.astype("<i8").tobytes()).hexdigest()
        np.save(CACHE/f"{key}_{f}.npy",pred,allow_pickle=False)
    print(key,log["samples"],log["positive"],flush=True)
    return log


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    p = argparse.ArgumentParser()
    p.add_argument("--prepared",action="store_true")
    args = p.parse_args()
    CACHE.mkdir(exist_ok=True)
    if not args.prepared:
        prepare()
    rec = {k:fit(k) for k in "se"}
    (CACHE/"models.json").write_text(json.dumps(rec,indent=2),encoding="utf8")
