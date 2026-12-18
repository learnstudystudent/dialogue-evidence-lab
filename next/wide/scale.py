"""Deterministic synthetic stress test. No sampling, timing or NLP claims."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import prod
from pathlib import Path
import argparse
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from solve import Instance, solve, verify


def action_count(d):
    counts = {(0,0):1}
    for c in d["costs"]:
        new = defaultdict(int,counts)
        for (taken,spent),v in counts.items():
            if taken<d["max_items"] and spent+c<=d["max_cost"]:
                new[taken+1,spent+c] += v
        counts = new
    return sum(counts.values())


def table_count(d):
    """Each active endpoint has one unit, so integer tables are perfect matchings."""
    counts = {():1}
    peak = 1
    for r,(a,b) in enumerate(zip(d["start_mass"],d["end_mass"])):
        assert a in (0,1) and b in (0,1)
        new = defaultdict(int)
        for unmatched,num in counts.items():
            pool = unmatched+(r,) if a else unmatched
            # At most one end at r. Choose one unmatched start, then check expiry.
            for l in (pool if b else [None]):
                left = tuple(i for i in pool if i!=l)
                if not left or r-left[0]+1<d["width"]:
                    new[left] += num
        counts = new
        peak = max(peak,len(counts))
    return counts[()],peak


def independent(d,actions,tables):
    # Exhaustive action count and inclusion-exclusion permanent at n=12.
    c,k,B = d["costs"],d["max_items"],d["max_cost"]
    assert actions==sum(sum(c[i] for i in subset)<=B for j in range(k+1)
                        for subset in combinations(range(len(c)),j))
    left = [i for i,x in enumerate(d["start_mass"]) if x]
    right = [j for j,y in enumerate(d["end_mass"]) if y]
    m = len(left)
    bits = [sum(1<<i for i,r in enumerate(right) if 0<=r-l<d["width"]) for l in left]
    assert tables==sum((-1)**(m-S.bit_count()) * prod((S&row).bit_count() for row in bits)
                       for S in range(1<<m))


def one(n,h,limit,*,warm=False,certificates=None):
    j = h-3
    s = [1]*(n-j)+[0]*j
    data = dict(width=h,max_items=5,max_cost=8,costs=[1+i%3 for i in range(n)],
                start_mass=s,end_mass=list(reversed(s)))
    tables,peak = table_count(data)
    choices = action_count(data)
    if n==12:
        independent(data,choices,tables)
    r = solve(Instance(data),limit,warm=warm)
    if certificates is not None and h==6 and n in (48,96):
        certificates.append(r)
    lo,hi = verify(r)
    return dict(n=n,width=h,total_mass=n-j,choices=choices,integer_tables=tables,
                peak_unmatched_states=peak,implicit_loss_entries=tables*choices,
                rounds=r["rounds"],closed=lo==hi,bounds=[str(lo),str(hi)],
                gap_over_total=str(F(hi-lo,n-j)),primal_support=len(r["selection"]),
                dual_support=len(r["opponent"]))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = argparse.ArgumentParser()
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--full",action="store_true",help="warm basis reuse, up to 140 iterations")
    args = parser.parse_args()
    out = dict(round_limit=(140 if args.full else 40),instances=[])
    certificates = []
    for n in (12,24,48,96):
        for h in (4,5,6):
            row = one(n,h,out["round_limit"],warm=args.full,certificates=certificates)
            print(n,h,"rounds",row["rounds"],row["bounds"],"implicit entries",
                  row["implicit_loss_entries"],flush=True)
            out["instances"].append(row)
    path = HERE/("scale_full.json" if args.full else "scale.json")
    if args.full:
        target = HERE/"large_certificates.json"
        if args.write:
            target.write_bytes((json.dumps(certificates,separators=(",",":"))+"\n").encode())
        else:
            assert certificates==json.loads(target.read_bytes())
    if args.write:
        path.write_bytes((json.dumps(out,indent=2)+"\n").encode())
    else:
        assert json.loads(path.read_bytes())==out
    print("PASS",sum(x["closed"] for x in out["instances"]),"closed out of",len(out["instances"]))
