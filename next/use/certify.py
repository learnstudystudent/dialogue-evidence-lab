"""Post hoc. Does a zero endpoint regret certificate imply an actual reference hit?"""
from pathlib import Path
from time import perf_counter
import json
import argparse
import sys
from hashlib import sha256
import numpy as np
from search import Endpoints, minimize, validated, _pack, objective, ROOT, Ensemble,CACHE
sys.path.insert(0,str(ROOT/"robust_review"))
import disjoint
from evaluate import ci_table


def run():
    features = ROOT/"fusion"/".cache"
    rows,nodes,regret,spans,more,ids = [],[],[],[],[],[]
    t0 = perf_counter()
    forest = Ensemble(CACHE/"fusion_g.npz")
    for f in range(4):
        with np.load(features/f"validation_{f}_X.npz",allow_pickle=False) as z:
            grid,meta = z["grid"],z["meta"]
            score = forest.score(z["x"])
        ref = np.load(features/f"score_X_{f}_g.npy",allow_pickle=False)
        assert np.array_equal(score,ref)
        with np.load(features/f"decoded_X_{f}.npz",allow_pickle=False) as z:
            known = z["y"][:,4]
        a = b = 0
        for t,row in enumerate(meta):
            cap,n = map(int,row[6:8])
            part = grid[a:a+n]
            c,r = part[:,1],part[:,0]
            ng = int(r.sum())
            w = np.zeros((n,3),dtype=np.int64)
            w[r[:,None]>np.arange(3)] = score[b:b+ng]
            law = Endpoints.from_joint(w,np.r_[r[1:]==1,True])
            _,cost,k,B = validated(w,c,10,cap)
            x,_ = _pack(w,cost,k,B)
            cert = law.regret(x,c,10,cap)
            v,z,d = disjoint.minimize(law.base,law.delta,c,10,cap)
            assert law.regret(z,c,10,cap).regret==v<=cert.regret
            root = minimize(law,c,10,cap,max_nodes=500)
            assert root.lower<=v<=root.optimum
            if root.closed:
                assert root.optimum==v
            assert objective(cert.witness,cert.rival)-objective(cert.witness,x)==cert.regret
            assert objective(cert.witness,cert.rival)==_pack(cert.witness,cost,k,B)[1]
            # Truth is read only after optimization.
            h = [int(part[m,2].sum()==row[3]) for m in (x,z,root.midpoint,root.maximin)]
            assert h[0]==known[t]
            ids.append(int(row[0]))
            rows.append(h)
            nodes.append([d,root.nodes,int(root.closed)])
            regret.append([cert.regret/law.total,v/law.total])
            more.append(int(cert.regret>v))
            lo,hi = law.bounds(x)
            spans.append((hi-lo)/law.total)
            a += n
            b += ng
        assert a==len(grid) and b==len(score)
        print("fold",f,len(rows),round(perf_counter()-t0,1),"s",flush=True)
    y,nodes,reg,span = [np.asarray(a) for a in (rows,nodes,regret,spans)]
    assert len(y)==3766 and y[:,0].sum()==2013
    gap = y[:,1]-y[:,0]
    ci = ci_table(gap[:,None],np.asarray(ids))[0]
    def bucket(mask):
        return dict(n=int(mask.sum()),joint_hits=int(y[mask,0].sum()),exact_hits=int(y[mask,1].sum()))
    def dist(x):
        return dict(mean=round(float(x.mean()),9),p50_90_95_99_100=np.quantile(x,[.5,.9,.95,.99,1]).round(9).tolist())
    return dict(n=len(y),hits=dict(zip(("joint","minimax","middle","maximin"),map(int,y.sum(axis=0)))),
        joint_regret=dist(reg[:,0]),exact_regret=dist(reg[:,1]),span_of_joint=dist(span),
        exact_nodes=dist(nodes[:,0]),capped_search_agreements=int(nodes[:,2].sum()),strictly_improved=sum(more),
        unchanged_score=bucket(span==0),zero_regret=bucket(reg[:,0]==0),
        positive_up_to_1pct=bucket((reg[:,0]>0)&(reg[:,0]<=.01)),above_1pct=bucket(reg[:,0]>.01),
        exact_minus_joint=dict(wins=int((gap>0).sum()),losses=int((gap<0).sum()),
            pp=round(100*float(gap.mean()),6),ci_dialog=ci))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    p = argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args = p.parse_args()
    obj = run()
    dest = Path(__file__).with_name("certificate.json")
    if args.write:
        dest.write_bytes((json.dumps(obj,indent=2)+"\n").encode())
    else:
        assert json.loads(dest.read_text(encoding="utf8"))==obj
    print("PASS",obj["hits"],obj["zero_regret"],obj["capped_search_agreements"])
