"""Independent enumeration of all feasible subsets in small artificial instances."""
from itertools import combinations
from random import Random
import numpy as np
from packing import compare, solve


def trial(repeats=1200):
    rng = Random(20261216)
    cases = checked = 0
    for _ in range(repeats):
        n = rng.randrange(1,11)
        k = rng.randrange(n+2)
        b = rng.choice([None,0,rng.randrange(1,30)])
        c = [rng.randrange(0,9) for i in range(n)]
        s = [rng.randrange(12) for i in range(n)]
        labels = [rng.random() < .35 for _ in range(n)]
        w = np.zeros((n,3),dtype=np.int64)
        groups = {}
        for i in range(n):
            for j in range(min(3,i+1)):
                if any(labels[i-j+1:i+1]):
                    continue
                w[i,j] = rng.randrange(15)
                groups[frozenset(range(i-j,i+1))] = int(w[i,j])
        def values(subset):
            x = set(subset)
            return [sum(z for a,z in groups.items() if a<=x),sum(s[i] for i in x),
                    sum(z*len(a&x) for a,z in groups.items())]
        best = [0,0,0]
        for q in range(min(k,n)+1):
            for subset in combinations(range(n),q):
                if b is None or sum(c[i] for i in subset)<=b:
                    best = list(map(max,best,values(subset)))
                    checked += 1
        results = compare(w,s,c,k,b)
        for j,method in enumerate("DIM"):
            keep = np.flatnonzero(results[method])
            assert values(keep)[j]==best[j]
        idx,score = solve(w,c,k,b)
        assert values(idx)[0]==score==best[0]
        cases += 1
    print("PASS",cases,"instances",checked,"subsets (including empty)")
    return cases,checked


if __name__=="__main__":
    trial()
