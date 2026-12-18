"""Exhaustive truth-table and rank-bijection checks, independent of the Lean proof."""
from itertools import combinations,product
from math import comb
from random import Random
from collections import Counter
from pathlib import Path
import json
import argparse
from codec import Code, NonInterval

HERE = Path(__file__).resolve().parent


def all_families(n):
    u = frozenset(range(n))
    subsets = [frozenset(i for i in u if mask>>i&1) for mask in range(1,1<<n)]
    for m in range(1,len(subsets)+1):
        for family in combinations(subsets,m):
            if frozenset.union(*family)==u:
                yield family


def run():
    counts = Counter()
    for n in range(1,5):
        all_sets = [frozenset(j for j in range(n) if i>>j & 1) for i in range(1<<n)]
        # One representative per full predicate, obtained from all raw families.
        variants = {}
        for f in all_families(n):
            h = tuple(any(g<=x for g in f) for x in all_sets)
            variants[h] = f
            counts["families"] += 1
        for gap in product((1,2),repeat=n-1):
            pos = [0]
            for d in gap:
                pos.append(pos[-1]+d)
            specs = [(tuple([1]*n),k,n) for k in range(n+1)]
            specs.extend((tuple((i+1)%3 for i in range(n)),n,b) for b in range(5))
            specs.extend((tuple((i+1)%3 for i in range(n)),2,b) for b in range(4))
            for w,k,b in specs:
                code = Code(w,k,b,pos)
                legal = [i for i,x in enumerate(all_sets) if len(x)<=k and sum(w[j] for j in x)<=b]
                ids,inv = {},{}
                for h,f in variants.items():
                    truth = tuple(h[i] for i in legal)
                    chunks = [all_sets[i] for i in legal if h[i] and not any(h[j] and all_sets[j]<all_sets[i] for j in legal)]
                    good = all(pos[max(g)]-pos[min(g)]+1==len(g) for g in chunks)
                    bits = code.pack(f)
                    back = code.unpack(bits)
                    assert tuple(any(g<=all_sets[i] for g in back) for i in legal)==truth
                    assert (bits[0]=="0")==good
                    counts["projections"] += 1
                    counts["queries"] += len(legal)
                    if good:
                        rank = code.encode(f)
                        ids.setdefault(truth,rank)
                        inv.setdefault(rank,truth)
                        assert rank==ids[truth] and inv[rank]==truth and code.decode(rank)==back
                        assert rank==code.encode(code.witness(rank))
                    else:
                        try:
                            code.encode(f)
                            raise AssertionError("invalid interval accepted")
                        except NonInterval:
                            counts["fallback"] += 1
                assert len(ids)==len(inv)==code.count and sorted(inv)==list(range(code.count))
                counts["domains"] += 1
    rng = Random(20261216)
    for n in (1,2,3,4,10,32,64,128,512):
        full = Code([1]*n)
        assert full.count==comb(2*n+2,n+1)//(n+2)-1
        for k in (0,1,2,7,n):
            obj = Code([rng.randrange(9) for i in range(n)],k,5*k)
            for r in [0,obj.count-1]+[rng.randrange(obj.count) for i in range(6)]:
                assert obj.encode(obj.witness(r))==r
                counts["roundtrips"] += 1
    for bad in ("","1","0001010","02","101"):
        try:
            Code([1,1,1],2).unpack(bad)
            raise AssertionError("malformed string accepted")
        except ValueError:
            counts["malformed"] += 1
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
