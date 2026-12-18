"""Evaluate the endpoint minimax selector. Local tables stay under .cache."""
from pathlib import Path
from time import perf_counter
import argparse
import json
from hashlib import sha256
from collections import Counter
import numpy as np
from minimax import Endpoints,minimize
from experiment import questions,summarize
from packing import _pack,validated
from evaluate import ci_table
from retrieve import CACHE

HERE = Path(__file__).resolve().parent
PRIVATE = HERE/".cache"
RULES = ("exact","middle","maximin","joint")


def cases(kind):
    if kind=="held_out":
        yield from questions()
        return
    home = HERE.parent/"inductive"
    ref = json.loads((home/"results.json").read_text(encoding="utf8"))
    names = json.loads((CACHE/"domains.json").read_text(encoding="utf8"))
    for f,d in enumerate(names):
        with np.load(CACHE/f"validation_{f}.npz",allow_pickle=False) as raw:
            grid,meta = raw["grid"],raw["meta"]
        g = np.load(home/f".cache/score_{f}_g.npy",allow_pickle=False)
        assert sha256(g.astype("<i8").tobytes()).hexdigest()==ref["folds"][d]["g"]["score_sha256"]
        a = b = 0
        for row in meta:
            n = int(row[7])
            block = grid[a:a+n]
            sizes = block[:,0]
            m = int(sizes.sum())
            weights = np.zeros((n,3),dtype=np.int64)
            weights[sizes[:,None]>np.arange(3)] = g[b:b+m]
            yield weights,block[:,1],np.r_[sizes[1:]==1,True],None,int(row[6]),block[:,2],int(row[3]),int(row[0])
            a += n
            b += m
        assert a==len(grid) and b==len(g)


def work(kind):
    t0 = perf_counter()
    rows,counts,totals,ids,exactness = [],[],[],[],[]
    equals = Counter()
    for j,(w,c,edges,_,cap,member,truth,dlg) in enumerate(cases(kind)):
        law = Endpoints.from_joint(w,edges)
        assert law.total>0
        res = minimize(law,c,10,cap,max_nodes=20000)
        if not res.closed:
            raise RuntimeError(f"case {j} open: [{res.lower},{res.optimum}]")
        _,cost,k,b = validated(w,c,10,cap)
        orig,_ = _pack(w,cost,k,b)
        out = [res.selected,res.midpoint,res.maximin,orig]
        check = law.regret(orig,c,10,cap)
        regs = [res.optimum,res.initial,res.maximin_regret,check.regret]
        assert min(regs)==res.optimum and res.optimum==res.lower
        cert = law.regret(res.selected,c,10,cap)
        assert cert.regret==res.optimum
        _,value = _pack(cert.witness,cost,k,b)
        from packing import objective
        assert value-objective(cert.witness,res.selected)==res.optimum
        # Labels are only looked up after the minimax search has returned.
        rows.append([[int(member[x].sum()==truth),int(c[x].sum()),int(x.sum()),r] for x,r in zip(out,regs)])
        for tag,x in zip(RULES[1:],out[1:]):
            equals[tag] += int(np.array_equal(x,out[0]))
        ids.append(dlg)
        totals.append(law.total)
        counts.append([res.nodes,res.evaluated])
        exactness.append(res.closed)
        if (j+1)%500==0:
            print(kind,j+1,"nodes max",max(a[0] for a in counts),round(perf_counter()-t0,1),"s",flush=True)
    a = np.asarray(rows,dtype=np.int64)
    assert len(a)==3766 and all(exactness)
    y,s,z,r = a.transpose(2,0,1)
    totals = np.asarray(totals,dtype=np.int64)
    PRIVATE.mkdir(exist_ok=True)
    np.savez(PRIVATE/f"{kind}.npz",scores=a,totals=totals,nodes=np.array(counts))
    rec = dict(n=len(a),closed=sum(exactness),nodes=summarize(np.asarray(counts)[:,0]),
               evaluations=summarize(np.asarray(counts)[:,1]),identical=dict(equals),rules={})
    dif = y[:,:1]-y[:,1:]
    ci = ci_table(dif,np.asarray(ids))
    for j,name in enumerate(RULES):
        entry = rec["rules"][name] = dict(regret=summarize(r[:,j]/totals),hits=int(y[:,j].sum()),
            word_sum=int(s[:,j].sum()),unit_sum=int(z[:,j].sum()),exact_strictly_better=int((r[:,0]<r[:,j]).sum()))
        if j:
            v = dif[:,j-1]
            entry["exact_minus_hits"] = dict(win=int((v>0).sum()),loss=int((v<0).sum()),
                    pp=round(float(v.mean())*100,6),ci_dialogue=ci[j-1])
        print(kind,name,entry["hits"],entry["regret"]["mean"],entry["exact_strictly_better"],flush=True)
    print("nodes",rec["nodes"],flush=True)
    assert rec["rules"]["joint"]["hits"]=={"held_out":1776,"inductive":1767}[kind]
    return rec


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    p = argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    p.add_argument("--source",choices=["both","held_out","inductive"],default="both")
    args = p.parse_args()
    for kind in ("held_out","inductive"):
        if args.source not in ("both",kind):
            continue
        data = work(kind)
        path = HERE/f"{kind}.json"
        if args.write:
            path.write_bytes((json.dumps(data,indent=2)+"\n").encode())
        else:
            assert json.loads(path.read_text(encoding="utf8"))==data
            print("PASS",kind)
