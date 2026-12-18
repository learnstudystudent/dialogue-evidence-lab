"""Evaluate frozen outputs. Arrays in .cache are numerical, not for redistribution."""
from hashlib import sha256
import json
import argparse
from time import perf_counter
import numpy as np

from packing import compare
from retrieve import SEED, CACHE, HERE, BASE

METHODS = list(BASE) + ["D","I","M","G"]


def validate_scores(fold,label,notes):
    group,item = [np.load(CACHE/f"score_{label}_{fold}_{t}.npy",allow_pickle=False) for t in "gi"]
    for task,values in zip("gi",(group,item)):
        assert notes["scores"][str(fold)+task]==sha256(values.astype("<i8").tobytes()).hexdigest()
    return group,item


def decode(g,i,grid,meta):
    offset = goffset = 0
    out,spent,chosen = [],[],[]
    for row in meta:
        cap,n = map(int,row[6:8])
        rows = grid[offset:offset+n]
        # Only costs and valid lengths enter inference. No truth read here.
        runs,cost = rows[:,0],rows[:,1]
        ng = int(runs.sum())
        w = np.zeros((n,3),dtype=np.int64)
        w[np.arange(3)<runs[:,None]] = g[goffset:goffset+ng]
        s = i[offset:offset+n]
        opts = [compare(w,s,cost,10,b) for b in (None,cap)]
        # Score against union of all annotated references, including out-of-pool items.
        member = rows[:,2]
        truth_n = row[3]
        assert int(member.sum()==truth_n)==row[4]
        masks = [opt[method] for opt in opts for method in "DIMG"]
        out.append([int(member[m].sum()==truth_n) for m in masks])
        spent.append([int(cost[m].sum()) for m in masks])
        chosen.append([int(m.sum()) for m in masks])
        offset += n
        goffset += ng
    assert offset==len(i)==len(grid) and goffset==len(g)
    return tuple(map(np.asarray,(out,spent,chosen)))


def ci_table(x,cluster,repeats=10000):
    """Resample clusters jointly for every column. Return percentage-point intervals."""
    keys,z = np.unique(cluster,return_inverse=True)
    size = np.bincount(z)
    n = len(keys)
    agg = np.zeros((n,x.shape[1]),dtype=np.int64)
    np.add.at(agg,z,x)
    rng = np.random.default_rng(SEED)
    batch = []
    for a in range(0,repeats,128):
        draws = rng.integers(0,n,(min(128,repeats-a),n))
        batch.append(agg[draws].sum(axis=1)*100/size[draws].sum(axis=1)[:,None])
    return np.quantile(np.concatenate(batch),[.025,.975],axis=0).T.round(6).tolist()


def table(y,c,meta,names,folds,count=None):
    assert len(y)==len(c)==len(meta)==len(folds)
    assert y.shape[1]==len(METHODS)
    cmpidx = [j for j,x in enumerate(METHODS) if x!="D"]
    d = y[:,METHODS.index("D"),None] - y[:,cmpidx]
    ci = ci_table(d,meta[:,0])
    ci_doc = ci_table(d,meta[:,1])
    res = dict(n=len(y),dialogues=len(set(meta[:,0])),document_sets=len(set(meta[:,1])),
               hits=dict(zip(METHODS,map(int,y.sum(axis=0)))),
               word_sum=dict(zip(METHODS,map(int,c.sum(axis=0)))),D_against={})
    if count is not None:
        res["unit_sum"] = dict(zip("DIMG",map(int,count.sum(axis=0))))
    for pos,j in enumerate(cmpidx):
        diff = d[:,pos]
        res["D_against"][METHODS[j]] = dict(win=int((diff>0).sum()),loss=int((diff<0).sum()),
            net=int(diff.sum()),pp=round(100*float(diff.mean()),6),ci_dialogue=ci[pos],ci_docset=ci_doc[pos])
    res["slices"] = {}
    for label,sel in [(name,folds==f) for f,name in enumerate(names)] + [
        ("single",meta[:,3]==1),("multiple",meta[:,3]>1),("same_doc",meta[:,2]==1),
        ("switched",meta[:,2]==0),("no_prev_doc",meta[:,2]<0),("inside_pool",meta[:,4]==1),
        ("fully_modelled",meta[:,8]==1),("other_shape_or_missing",meta[:,8]==0)]:
        z = y[sel]
        res["slices"][label] = dict(n=len(z),hits=dict(zip(METHODS,map(int,z.sum(axis=0)))))
    return res


def fold_record(fold,regime,logs):
    with np.load(CACHE/f"validation_{fold}.npz",allow_pickle=False) as z:
        grid,meta,h,c = [z[k] for k in ("grid","meta","base","costs")]
    label = str(fold) if regime=="held_out" else "all"
    g,i = validate_scores(fold,label,logs["folds"][label])
    y,spend,count = decode(g,i,grid,meta)
    assert np.all(spend[:,4:]<=meta[:,6:7])
    # This numeric artifact is private to local replication and not a release file.
    np.savez(CACHE/f"decoded_{label}_{fold}.npz",y=y,spend=spend,count=count)
    return meta,h,c,y,spend,count,np.full(len(meta),fold,dtype=int)


def run():
    start = perf_counter()
    logs = json.loads((CACHE/"fit.json").read_text(encoding="utf8"))
    names = json.loads((CACHE/"domains.json").read_text(encoding="utf8"))
    result = dict(training=logs,domains=names)
    for mode in ["held_out","pooled"]:
        data = []
        for fold in range(4):
            data.append(fold_record(fold,mode,logs))
            print(mode,names[fold],round(perf_counter()-start,1),"seconds",flush=True)
        meta,h,c,y,spend,count,folds = [np.concatenate(items) for items in zip(*data)]
        assert len(meta)==3766 and len(set(meta[:,0]))==661
        assert (meta[:,9]==1).all() or (meta[:,9]>1).any()
        result["data"] = dict(multi_document=int((meta[:,9]>1).sum()),pool=int(meta[:,4].sum()),
                              whole_group_modelled=int(meta[:,8].sum()),
                              possible_cap=int(((meta[:,4]>0)&(meta[:,5]<=meta[:,6])&(meta[:,3]<=10)).sum()))
        record = result[mode] = {}
        for j,budget in enumerate(("ten","cap_F_words")):
            b = slice(len(BASE)*j,len(BASE)*(j+1))
            t = slice(j*4,(j+1)*4)
            hits = np.column_stack((h[:,b],y[:,t]))
            cost = np.column_stack((c[:,b],spend[:,t]))
            if j:
                assert np.all(cost<=meta[:,6:7])
            record[budget] = table(hits,cost,meta,names,folds,count[:,t])
            print(mode,budget,record[budget]["hits"],flush=True)
    return result


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run with assertions")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args = p.parse_args()
    path = HERE/"results.json"
    data = run()
    if args.write:
        path.write_bytes((json.dumps(data,indent=2,ensure_ascii=False)+"\n").encode())
    else:
        assert json.loads(path.read_text(encoding="utf8"))==data
        print("PASS full agreement")
