"""Post hoc paired comparison on the fixed semantic joint scores. Local arrays only."""
import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
from time import perf_counter
import sys
import numpy as np
from randomize import solve_mixed, Endpoints, HERE, _pack, validated, objective
sys.path.insert(0,str(HERE.parent / "robust_review"))
import disjoint


def interval(x,cluster,repeats=10000):
    """Keep fractional expected hit differences throughout the bootstrap."""
    keys,z = np.unique(cluster,return_inverse=True)
    size = np.bincount(z)
    delta = np.bincount(z,weights=x)
    assert abs(x.sum()-delta.sum())<1.e-8
    rng = np.random.default_rng(20261216)
    batch = []
    for a in range(0,repeats,128):
        draws = rng.integers(0,len(keys),(min(128,repeats-a),len(keys)))
        batch.append(delta[draws].sum(axis=1)*100/size[draws].sum(axis=1))
    return np.quantile(np.concatenate(batch),[.025,.975]).round(6).tolist()


def dist(mix):
    return [[str(p), (np.flatnonzero(x)+1).tolist()] for p,x in mix]


def stream():
    features = HERE.parent / "fusion" / ".cache"
    for f in range(4):
        with np.load(features/f"validation_{f}_X.npz",allow_pickle=False) as z:
            grid,meta = z["grid"],z["meta"]
        score = np.load(features/f"score_X_{f}_g.npy",allow_pickle=False)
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
            yield f,t,row,part,c,w,cap,law,known[t]
            a += n
            b += ng
        assert a==len(grid) and b==len(score)


def run(limit=None):
    t0 = perf_counter()
    traces = sha256()
    records,ids = [],[]
    for f,t,row,part,c,w,cap,law,known in stream():
        _,cost,k,B = validated(w,c,10,cap)
        x,_ = _pack(w,cost,k,B)
        v,z,_ = disjoint.minimize(law.base,law.delta,c,10,cap)
        mix = solve_mixed(law,c,10,cap, max_rounds=None)
        assert mix.closed and v >= mix.upper >= F(mix.midpoint_regret,2)
        w1 = law.witness(mix.rival)
        assert objective(w1,mix.rival)==_pack(w1,cost,k,B)[1]
        assert sum(p*(objective(w1,mix.rival)-objective(w1,u)) for p,u in mix.selection)==mix.upper
        assert all(q.sum()<=k and c[q].sum()<=cap for _,q in mix.selection+mix.opponent)
        # Only now look up the physical references.
        def hit(selection):
            return int(part[selection,2].sum()==row[3])
        h,g = hit(x),hit(z)
        assert h==known
        expected = sum(p*hit(u) for p,u in mix.selection)
        ids.append(int(row[0]))
        rec = [h,g,float(expected),v/law.total,float(mix.upper/law.total),
               int(mix.upper<v),len(mix.selection),len(mix.opponent),mix.rounds,
               int(expected>g),int(expected<g),int(mix.upper.denominator.bit_length())]
        records.append(rec)
        traces.update(json.dumps([f,t,dist(mix.selection),dist(mix.opponent),str(mix.upper),
                                  str(expected),v,h,g],separators=(',',':')).encode()+b'\n')
        if len(records)%250==0 or mix.rounds>30:
            print(f,t,len(records),mix.rounds,round(perf_counter()-t0,1),flush=True)
        if limit is not None and len(records)>=limit:
            break
    a = np.asarray(records)
    if limit is None:
        assert len(a)==3766 and list(a[:,:2].sum(axis=0))==[2013,2011]
        assert round(a[:,3].mean(),9)==0.003157698
    def stats(x):
        return dict(mean=round(float(x.mean()),10),quantiles_50_90_95_99_100=np.quantile(x,[.5,.9,.95,.99,1.]).round(10).tolist())
    def compare(i):
        gap= a[:,2]-a[:,i]
        ci = interval(gap,np.asarray(ids))
        return dict(pp=float((100*gap.mean()).round(7)),ci_dialog=ci)
    def histogram(i):
        return {str(k):int(v) for k,v in sorted(Counter(map(int,a[:,i])).items())}
    print("elapsed",round(perf_counter()-t0,2))
    return dict(n=len(a),trace_sha256=traces.hexdigest(),closed=int(len(a)),
         hits=dict(joint=int(a[:,0].sum()),deterministic=int(a[:,1].sum()),mixed_expected=round(float(a[:,2].sum()),8)),
         regret=dict(deterministic=stats(a[:,3]),mixed=stats(a[:,4]),strictly_reduced=int(a[:,5].sum()),
                     zero=int((a[:,4]==0).sum()),positive_equal=int(((a[:,4]>0)&(a[:,5]==0)).sum())),
         comparison_to_deterministic=compare(1),comparison_to_joint=compare(0),
         expected_hit_higher_than_fixed=int(a[:,9].sum()),expected_hit_lower_than_fixed=int(a[:,10].sum()),
         support=histogram(6),opponent_support=histogram(7),rounds=stats(a[:,8]),denominator_bits=stats(a[:,11]))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    p = argparse.ArgumentParser()
    m = p.add_mutually_exclusive_group()
    m.add_argument("--write",action="store_true")
    m.add_argument("--limit",type=int)
    args = p.parse_args()
    obj = run(args.limit)
    dest = HERE/"results.json"
    if args.limit:
        print(json.dumps(obj,indent=2))
    elif args.write:
        dest.write_bytes((json.dumps(obj,indent=2)+"\n").encode())
    else:
        assert json.loads(dest.read_text(encoding="utf8"))==obj
    print("PASS",obj["hits"],obj["regret"],obj["support"])
