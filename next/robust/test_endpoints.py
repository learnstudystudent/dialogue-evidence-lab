"""Oracle by direct table enumeration. No use of the analytic parameterization."""
from collections import defaultdict, Counter
from itertools import combinations_with_replacement, product
import argparse
import json
from pathlib import Path
import numpy as np
from endpoints import Endpoints

HERE = Path(__file__).resolve().parent


def run():
    counts = Counter()
    for n in range(1,6):
        possible = [(i,j) for i in range(n) for j in range(i,min(n,i+3))]
        families = defaultdict(list)
        masks = list(product((0,1),repeat=n))
        mat = np.array(masks,dtype=np.int64)
        for m in range(1,5):
            for entries in combinations_with_replacement(possible,m):
                s = tuple(sum(l==i for l,r in entries) for i in range(n))
                e = tuple(sum(r==i for l,r in entries) for i in range(n))
                scores = tuple(sum(all(x[l:r+1]) for l,r in entries) for x in masks)
                families[s,e].append(scores)
                counts["tables"] += 1
        counts["fibers"] += len(families)
        for (s,e),vals in families.items():
            obj = Endpoints(s,e)
            a = np.array(vals)
            truth = a[:,:,None]-a[:,None,:]
            lo,hi = truth.min(axis=0),truth.max(axis=0)
            # Check the whole matrix by a vectorized, independent application of
            # the proposed formula. Additionally call the public API per pair
            # in every nontrivial fiber and in all n<=3 singleton fibers.
            marks = np.zeros_like(mat)
            for j in range(1,n-1):
                marks[:,j] = mat[:,j]*(1-mat[:,j-1])*(1-mat[:,j+1])
            b = np.zeros(len(masks),dtype=np.int64)
            for r in range(n):
                for j in range(min(r+1,3)):
                    b += obj.base[r,j]*mat[:,r-j:r+1].prod(axis=1)
            assert tuple(b) in vals and np.array_equal(b,a.min(axis=0))
            exact_high = (b[:,None]-b[None,:]+
                          ((marks[:,None,:]*(1-marks[None,:,:]))*obj.delta).sum(axis=2))
            assert np.array_equal(exact_high,hi) and np.array_equal(-exact_high.T,lo)
            counts["all_pairs"] += len(masks)**2
            if len(vals)==1 and n>3:
                continue
            counts["ambiguous"] += int(len(vals)>1)
            for i,x in enumerate(masks):
                for j,y in enumerate(masks):
                    assert obj.bounds(x,y)==(lo[i,j],hi[i,j])
                    counts["api_pairs"] += 1
                    if hi[i,j]>lo[i,j] and i<j:
                        obj.witness(x,y)
                        counts["pair_witnesses"] += 1
            for cost,k,cap in (([1]*n,min(3,n),None),([i%3 for i in range(n)],2,2)):
                valid = (mat.sum(axis=1)<=k)&((mat@cost)<= (cap if cap is not None else n))
                keep,value = obj.maximin(cost,k,cap)
                assert value==a[:,valid].min(axis=0).max()
                for i,x in enumerate(masks):
                    if valid[i]:
                        cert = obj.regret(x,cost,k,cap)
                        assert cert.regret==hi[valid,i].max()
                        counts["regret_cases"] += 1
    for s,e in [([1,0],[0,0]),([0,1],[1,0]),([1,0,0,0],[0,0,0,1])]:
        try:
            Endpoints(s,e)
        except ValueError:
            counts["infeasible_rejections"] += 1
        else:
            raise AssertionError("infeasible marginals accepted")
    # Width four breaks isolation. Both tables have starts {0,1}, ends {2,3}.
    t,u = [(0,2),(1,3)],[(0,3),(1,2)]
    x = {1,2}
    assert [sum(set(range(i,j+1))<=x for i,j in v) for v in (t,u)]==[0,1]
    # A gap invalidates a spanning group even if a dense numbering is supplied.
    try:
        Endpoints([1,0,0],[0,0,1],[1,0,1])
    except ValueError:
        counts["boundary_rejections"] += 1
    else:
        raise AssertionError("spanning group across boundary accepted")
    return dict(counts)


if __name__=="__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args = p.parse_args()
    result = run()
    out = HERE/"verified.json"
    if args.write:
        out.write_bytes((json.dumps(result,indent=2)+"\n").encode())
    else:
        assert json.loads(out.read_text(encoding="utf8"))==result
    print("PASS",result)
