"""Enumerate all rival selections and every joint law in small integer fibers."""
from collections import Counter,defaultdict
from itertools import combinations_with_replacement,product
from pathlib import Path
import argparse
import json
import numpy as np
from minimax import Endpoints,minimize

HERE = Path(__file__).resolve().parent


def run():
    counts = Counter()
    for n in range(1,6):
        possibilities = [(l,r) for l in range(n) for r in range(l,min(l+3,n))]
        all_masks = np.array(list(product((0,1),repeat=n)),dtype=int)
        lookup = {tuple(row):i for i,row in enumerate(all_masks)}
        block = {g:all_masks[:,g[0]:g[1]+1].prod(axis=1) for g in possibilities}
        by = defaultdict(list)
        for m in range(1,5):
            for table in combinations_with_replacement(possibilities,m):
                s,e = (tuple(sum(pair[j]==i for pair in table) for i in range(n)) for j in [0,1])
                by[s,e].append(sum(block[g] for g in table))
                counts["tables"] += 1
        counts["fibers"] += len(by)
        for (s,e),rows in by.items():
            w = np.array(rows)
            for cost,k,b in [([1]*n,1,None),([1]*n,3,None),([i%3 for i in range(n)],2,1)]:
                valid = (all_masks.sum(axis=1)<=k)
                if b is not None:
                    valid &= (all_masks@cost)<=b
                oracle = (w[:,valid].max(axis=1)[:,None]-w).max(axis=0)
                r = minimize(Endpoints(s,e),cost,k,b)
                assert r.closed and r.optimum==r.lower==oracle[valid].min()
                assert r.initial==oracle[lookup[tuple(r.midpoint)]]
                i = lookup[tuple(r.selected)]
                assert valid[i] and oracle[i]==r.optimum and r.initial<=2*r.optimum
                counts["cases"] += 1
                counts["nonzero"] += int(r.optimum>0)
                counts["all_rival_comparisons"] += int(valid.sum())**2*len(rows)
    # Three doublets with mass 2a each. Two volatile internal singletons,
    # and a stable external singleton of mass a-1. The ratio tends to two.
    for a in (2,10,1000,10**6):
        w = np.zeros((5,3),dtype=np.int64)
        w[1:4,1] = 2*a
        w[4,0] = a-1
        law = Endpoints.from_joint(w)
        r = minimize(law,[1]*5,1)
        assert r.initial==2*a and r.optimum==a+1 and r.selected[4]
    counts["sharp_examples"] += 4
    # Additional randomized high-mass tests, using exact pairwise formulas.
    rng = np.random.default_rng(20261216)
    for _ in range(400):
        n = int(rng.integers(3,10))
        w = rng.integers(0,15,size=(n,3))
        w[0,1:] = 0
        w[1,2] = 0
        k = int(rng.integers(0,n+1))
        b = int(rng.integers(0,15))
        c = rng.integers(0,6,size=n)
        law = Endpoints.from_joint(w)
        r = minimize(law,c,k,b)
        rough = minimize(law,c,k,b,max_nodes=1)
        m = np.array(list(product((0,1),repeat=n)),dtype=int)
        m = m[(m.sum(axis=1)<=k)&(m@c<=b)]
        low = np.zeros(len(m),dtype=int)
        for end in range(n):
            for j in range(min(end+1,3)):
                low += m[:,end-j:end+1].prod(axis=1)*law.base[end,j]
        z = m.copy()
        z[:,1:] *= 1-m[:,:-1]
        z[:,:-1] *= 1-m[:,1:]
        gap = low[:,None]-low[None,:]+(z*law.delta)@(1-z).T
        regrets = gap.max(axis=0)
        assert r.optimum==min(regrets) and rough.lower<=r.optimum<=rough.optimum
        counts["random_cases"] += 1
        counts["max_nodes"] = max(counts["max_nodes"],r.nodes)
        counts["midpoint_improvements"] += int(r.optimum<r.initial)
    return dict(counts)


if __name__=="__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args = p.parse_args()
    res = run()
    out = HERE/"verified.json"
    if args.write:
        out.write_bytes((json.dumps(res,indent=2)+"\n").encode())
    else:
        assert json.loads(out.read_text(encoding="utf8"))==res
    print("PASS",res)
