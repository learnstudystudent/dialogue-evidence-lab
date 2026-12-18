"""Rebuild the frozen tree ensemble locally and store plain numeric nodes only."""
from pathlib import Path
import sys
import argparse
from hashlib import sha256
import json
import os

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CACHE = HERE/".cache"
sys.path[:0] = [str(ROOT/"decision"),str(ROOT/"fusion")]
import fit
import numpy as np
from numba import njit
from scipy.special import expit


@njit
def _walk(x,features,threshold,child,value,base):
    result = np.full(len(x),base,dtype=np.float64)
    for t in range(len(features)):
        for i in range(len(x)):
            node = 0
            while features[t,node]>=0:
                move = int(x[i,features[t,node]]>threshold[t,node])
                node = child[t,node,move]
            result[i] += value[t,node]
    return result


class Ensemble:
    def __init__(self,path):
        with np.load(path,allow_pickle=False) as z:
            f,h,c,v = [z[k] for k in ("features","threshold","child","value")]
            self.bias,self.cols,self.rate = float(z["bias"].item()),int(z["cols"].item()),int(z["rate"].item())
        if (f.shape!=(80,61) or h.shape!=f.shape or c.shape!=f.shape+(2,) or
            v.shape!=f.shape or self.cols not in (79,113) or self.rate not in (4,8) or
            f.dtype!=np.int32 or c.dtype!=np.int32 or h.dtype!=np.float64 or v.dtype!=np.float64
            or not np.isfinite(h).all() or not np.isfinite(v).all() or not np.isfinite(self.bias)
            or f.max()>=self.cols or f.min() < -1):
            raise ValueError("invalid exported forest")
        for t,j in zip(*np.nonzero(f>=0)):
            if not (c[t,j,:]>j).all() or not (c[t,j,:]<61).all():
                raise ValueError("children must be later nodes in the same tree")
        self.args = f,h,c,v,self.bias

    def score(self,x):
        if x.ndim!=2 or x.shape[1]!=self.cols or not np.isfinite(x).all():
            raise ValueError("bad feature array")
        p = expit(_walk(np.ascontiguousarray(x,dtype=np.float32),*self.args))
        return np.floor(10**9*(p/(p+self.rate*(1-p)))+.5).astype(np.int64)


def export(model,path,rate):
    f = np.full((80,61),-1,dtype=np.int32)
    h = np.zeros_like(f,dtype=np.float64)
    c = np.zeros((80,61,2),dtype=np.int32)
    v = np.zeros_like(h)
    assert len(model._predictors)==80 and model._baseline_prediction.size==1
    for t,(p,) in enumerate(model._predictors):
        for j,m in enumerate(p.nodes):
            if m["is_leaf"]:
                v[t,j] = m["value"]
            else:
                assert not m["is_categorical"]
                f[t,j],h[t,j] = m["feature_idx"],m["num_threshold"]
                c[t,j] = (m["left"],m["right"])
    np.savez(path,features=f,threshold=h,child=c,value=v,
             bias=float(model._baseline_prediction.item()),cols=model.n_features_in_,rate=rate)


def train(arm,task):
    rate = 8 if task=="g" else 4
    if arm=="fusion":
        from fit_fusion import train_matrix
        x,y = train_matrix("X",task)
        model = fit.newmodel().fit(x,y)
        del x,y
        source = ROOT/"fusion/.cache"
    elif arm=="lexical":
        model,_ = fit.train(task,range(4))
        source = ROOT/"decision/.cache"
    else:
        raise ValueError(arm)
    CACHE.mkdir(exist_ok=True)
    dest = CACHE/f"{arm}_{task}.npz"
    export(model,dest,rate)
    trees = Ensemble(dest)
    sizes = []
    for f in range(4):
        name = f"validation_{f}_X.npz" if arm=="fusion" else f"validation_{f}.npz"
        score = f"score_X_{f}_{task}.npy" if arm=="fusion" else f"score_all_{f}_{task}.npy"
        with np.load(source/name,allow_pickle=False) as z:
            a = z["x"]
        if task=="i":
            a = a[a[:,0]==1]
        saved = np.load(source/score,allow_pickle=False)
        p = trees.score(a)
        if not np.array_equal(p,saved):
            raise RuntimeError(f"export does not reproduce {int(np.count_nonzero(saved!=p))} scores")
        sizes.append(len(p))
    print("PASS",arm,task,sum(sizes),"held-out scores",flush=True)
    return sizes


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    p = argparse.ArgumentParser()
    p.add_argument("--model",choices=("lexical","fusion","both"),default="both")
    args = p.parse_args()
    for m in ("lexical","fusion"):
        if args.model in ("both",m):
            counts = {task:train(m,task) for task in ("g","i")}
            (CACHE/f"{m}_verification.json").write_text(json.dumps(counts),encoding="utf8")
