"""Strict leave-domain-out training: rebuild BM25 without the held-out domain."""
from pathlib import Path
import sys
import argparse
import gc
from time import perf_counter
from concurrent.futures import ProcessPoolExecutor
import json
from hashlib import sha256

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"decision"))
from fit import newmodel, weights
from retrieve import CACHE as UPSTREAM, SEED, BASE, Index, data, md2d_entries, iter_prefixes
from prepare import ground
from evaluate import decode, table
import numpy as np

CACHE = HERE/".cache"


def source_fold(held):
    start = perf_counter()
    dom = data("doc")["doc_data"]
    talks = data("dial_train")["dial_data"]
    names = sorted(dom)
    skip = names[held]
    del dom[skip],talks[skip]
    index = Index(md2d_entries(dom))
    assert all(key[0]!=skip for key in index.keys)
    counters = dict(held_out=skip,index_size=index.n,source_turns={})
    for f,d in enumerate(names):
        if f==held:
            continue
        sb,si,yb,yi = [],[],[],[]
        rng = np.random.default_rng(SEED+f)
        for chat in talks[d]:
            turns = chat["turns"]
            stream = ((t["role"]=="user",t["utterance"]) for t in turns)
            predictions = dict(iter_prefixes(index,stream))
            for pred,labels,member,*_ in ground(d,turns,predictions,index):
                x = pred["x"]
                single = pred["rows"][:,0]==pred["rows"][:,1]
                keep = labels | (rng.random(len(labels))<0.125)
                sb.append(x[keep])
                yb.append(labels[keep])
                keepi = (member>0) | (rng.random(len(member))<0.25)
                si.append(x[single][keepi])
                yi.append(member[keepi]>0)
        counters["source_turns"][d] = len(sb)
        np.savez(CACHE/f"exclude_{held}_use_{f}.npz",gx=np.concatenate(sb),gy=np.concatenate(yb),
                 ix=np.concatenate(si),iy=np.concatenate(yi))
        print("held",skip,"source",d,"turns",len(sb),round(perf_counter()-start,2),"s",flush=True)
        del sb,si,yb,yi
        gc.collect()
    (CACHE/f"meta_{held}.json").write_text(json.dumps(counters),encoding="utf8")
    return counters


def fit(held,task):
    x,y = [],[]
    for f in range(4):
        if f!=held:
            with np.load(CACHE/f"exclude_{held}_use_{f}.npz",allow_pickle=False) as z:
                x.append(z[task+"x"])
                y.append(z[task+"y"])
    x,y = np.concatenate(x),np.concatenate(y)
    model = newmodel().fit(x,y)
    meta = dict(n=len(x),positive=int(y.sum()))
    del x,y
    with np.load(UPSTREAM/f"validation_{held}.npz",allow_pickle=False) as z:
        a = z["x"]
    if task=="i":
        a = a[a[:,0]==1]
    pred = weights(model,a,4 if task=="i" else 8)
    meta["score_sha256"] = sha256(pred.astype("<i8").tobytes()).hexdigest()
    np.save(CACHE/f"score_{held}_{task}.npy",pred,allow_pickle=False)
    return meta,pred


def run():
    names = json.loads((UPSTREAM/"domains.json").read_text(encoding="utf8"))
    data,result = [],dict(folds={})
    for f,d in enumerate(names):
        notes = result["folds"][d] = json.loads((CACHE/f"meta_{f}.json").read_text(encoding="utf8"))
        assert d==notes["held_out"] and set(notes["source_turns"])==set(names)-{d}
        notes["g"],g = fit(f,"g")
        notes["i"],i = fit(f,"i")
        with np.load(UPSTREAM/f"validation_{f}.npz",allow_pickle=False) as z:
            grid,meta,h,c = [z[k] for k in ("grid","meta","base","costs")]
        y,spend,count = decode(g,i,grid,meta)
        assert np.all(spend[:,4:]<=meta[:,6:7])
        data.append((meta,h,c,y,spend,count,np.full(len(meta),f,dtype=int)))
        print(d,y[:,4:].sum(axis=0),flush=True)
    meta,h,c,y,spend,count,folds = [np.concatenate(items) for items in zip(*data)]
    assert len(meta)==3766 and len(set(meta[:,0]))==661
    for j,budget in enumerate(("ten","cap_F_words")):
        b = slice(len(BASE)*j,len(BASE)*(j+1))
        t = slice(j*4,(j+1)*4)
        hits = np.column_stack((h[:,b],y[:,t]))
        cost = np.column_stack((c[:,b],spend[:,t]))
        result[budget] = table(hits,cost,meta,names,folds,count[:,t])
        print(budget,result[budget]["hits"],flush=True)
    return result


def main():
    if not __debug__:
        raise RuntimeError("run with assertions")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    p.add_argument("--prepared",action="store_true",help="reuse exactly these local source-fold features")
    p.add_argument("--jobs",type=int,choices=range(1,5),default=2)
    args = p.parse_args()
    CACHE.mkdir(exist_ok=True)
    if not args.prepared:
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(source_fold,range(4)))
    result = run()
    out = HERE/"results.json"
    if args.write:
        out.write_bytes((json.dumps(result,indent=2)+"\n").encode())
    else:
        assert json.loads(out.read_text(encoding="utf8"))==result
        print("PASS")


if __name__=="__main__":
    main()
