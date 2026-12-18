"""Compute sharp model-regret certificates on the frozen cross-domain scores."""
from pathlib import Path
import json
import argparse
from collections import Counter
import numpy as np
from endpoints import Endpoints
from packing import _individual, _pack, objective, validated, marginals
from retrieve import CACHE
from evaluate import ci_table, validate_scores

HERE = Path(__file__).resolve().parent
TAGS = ("L","D","M","I")


def questions():
    logs = json.loads((HERE.parent/"decision/results.json").read_text(encoding="utf8"))
    for f in range(4):
        with np.load(CACHE/f"validation_{f}.npz",allow_pickle=False) as raw:
            grid,meta = raw["grid"],raw["meta"]
        group,items = validate_scores(f,str(f),logs["training"]["folds"][str(f)])
        a = b = 0
        for t in meta:
            n = int(t[7])
            g = grid[a:a+n]
            run,c = g[:,0],g[:,1]
            m = int(run.sum())
            w = np.zeros((n,3),dtype=np.int64)
            w[run[:,None]>np.arange(3)] = group[b:b+m]
            edges = np.r_[run[1:]==1,True]
            yield w,c,edges,items[a:a+n],int(t[6]),g[:,2],int(t[3]),int(t[0])
            a += n
            b += m
        assert a==len(grid)==len(items) and b==len(group)


def summarize(a):
    data = np.asarray(a,dtype=float)
    return dict(mean=round(float(np.mean(data)),9),
                quantiles_50_90_95_99_100=np.quantile(data,[.5,.9,.95,.99,1]).round(9).tolist(),
                zero=int((data==0).sum()),le_1pct=int((data<=.01).sum()))


def compare_rule(law,w,c,item,k,cap,member,ngold):
    _,cost,k,b = validated(w,c,k,cap)
    l,lv = law.maximin(c,k,cap)
    d,dv = _pack(w,cost,k,b)
    assert np.array_equal(law.item,marginals(w))
    m,_ = _individual(law.item,cost,k,b)
    i,_ = _individual(item,cost,k,b)
    result = {}
    for tag,x in zip(TAGS,(l,d,m,i)):
        lo,hi = law.bounds(x)
        nominal = objective(w,x)
        assert 0<=lo<=nominal<=hi<=law.total and lo<=lv and nominal<=dv
        cert = law.regret(x,c,k,cap)
        # Re-optimize the produced feasible joint table to check every worst rival.
        rival,v = _pack(cert.witness,cost,k,b)
        assert objective(cert.witness,cert.rival)==v
        assert v-objective(cert.witness,x)==cert.regret
        assert cert.regret+lo<=law.total
        result[tag] = dict(hit=int(member[x].sum()==ngold),cost=int(c[x].sum()),
            regret=cert.regret/law.total,span=(hi-lo)/law.total,
            worst=lo/law.total,nominal=nominal/law.total,
            nominal_loss=(dv-nominal)/law.total,worst_loss=(lv-lo)/law.total)
    return result,int(np.array_equal(d,l))


def aggregate(rows,dialogs):
    y = np.array([[r[t]["hit"] for t in TAGS] for r,_ in rows])
    data = dict(n=len(rows),same_L_D=sum(s for _,s in rows),rules={})
    for t in TAGS:
        q = [r[t] for r,_ in rows]
        d = data["rules"][t] = dict(hits=sum(r["hit"] for r in q),total_cost=sum(r["cost"] for r in q))
        for key in ("regret","span","worst","nominal","nominal_loss","worst_loss"):
            d[key] = summarize([r[key] for r in q])
    diff = y[:,:1]-y[:,1:]
    ci = ci_table(diff,np.asarray(dialogs))
    data["L_against"] = {tag:dict(wins=int((diff[:,i]>0).sum()),losses=int((diff[:,i]<0).sum()),
            pp=round(float(diff[:,i].mean())*100,6),ci=ci[i]) for i,tag in enumerate(TAGS[1:])}
    return data


def run():
    by = {"ten":[],"cap_F_words":[]}
    dialogs = []
    counts = Counter()
    for w,c,breaks,item,cap,member,ngold,dlg in questions():
        law = Endpoints.from_joint(w,breaks)
        assert law.total>0
        counts["rows"] += len(w)
        counts["ambiguous_rows"] += int(np.count_nonzero(law.delta))
        counts["ambiguous_turns"] += int(np.any(law.delta))
        counts["noncanonical_inputs"] += int(not np.array_equal(law.base,w))
        dialogs.append(dlg)
        for key,limit in (("ten",None),("cap_F_words",cap)):
            by[key].append(compare_rule(law,w,c,item,10,limit,member,ngold))
    assert len(dialogs)==3766
    result = dict(counts=dict(counts))
    ref = json.loads((HERE.parent/"decision/results.json").read_text(encoding="utf8"))["held_out"]
    for key in by:
        result[key] = aggregate(by[key],dialogs)
        for tag,entry in result[key]["rules"].items():
            if tag!="L":
                assert ref[key]["hits"][tag]==entry["hits"]
            print(key,tag,entry["hits"],entry["regret"])
    return result


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    p = argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args = p.parse_args()
    path = HERE/"results.json"
    a = run()
    if args.write:
        path.write_bytes((json.dumps(a,indent=2)+"\n").encode())
    else:
        assert json.loads(path.read_text(encoding="utf8"))==a
        print("PASS")
