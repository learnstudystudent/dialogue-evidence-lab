"""Exhaustive small-case verification using bit masks and direct threshold checks."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations_with_replacement, product
import argparse
import json
from pathlib import Path
import sys
import operator as op
from functools import reduce
from coupled import interval, upper, relaxed, reciprocal
from fetch_rank import need

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/"evidence"))
from evidence_bounds import Margins,qrels_bounds


def families(n):
    u=(1<<n)-1
    for flag in range(1,1<<u):
        f=tuple(i for i in range(1,u+1) if flag>>(i-1)&1)
        if reduce(op.or_,f)==u:
            yield f


def masks(n):
    u=(1<<n)-1
    for m in range(1,5):
        for f in combinations_with_replacement(range(1,u+1),m):
            if reduce(op.or_,f)!=u:
                continue
            deg=tuple(sum(bool(x>>i&1) for x in f) for i in range(n))
            size=tuple(sorted(x.bit_count() for x in f))
            yield f, (size,deg)


def gains(ranks):
    out=[None]*(1<<len(ranks))
    for rank in sorted(set(ranks)):
        cover=sum((1<<i) for i,k in enumerate(ranks) if k<=rank)
        # Value 6,3,0 for ranks 1,2 and a miss. No reference to the solver.
        for h in range(1,len(out)):
            if out[h] is None and (cover & h)==h:
                out[h]={1:6,2:3,101:0}[rank]
    return out


def test():
    stats=Counter()
    for n in range(1,5):
        fs=list(families(n))
        stats["distinct_covering_families"]+=len(fs)
        costs={f:min(x.bit_count() for x in f) for f in fs}
        hist=defaultdict(list)
        if n<=3:
            for f,spec in masks(n):
                hist[spec].append(f)
        stats["degree_classes"]+=len(hist)
        rs=list(product((1,2,101),repeat=n))
        pairs=product(rs,repeat=2) if n<=3 else [
            ((1,2,101,101),(101,101,2,1)),
            ((1,2,2,101),(2,101,1,1)),
            ((1,1,1,1),(2,101,1,2)),
            ((101,2,1,2),(101,2,1,2))]
        for a,b in pairs:
            sa,sb=gains(a),gains(b)
            score={f:max(sa[g] for g in f)-max(sb[g] for g in f) for f in fs}
            val=defaultdict(list)
            for f in fs:
                val[costs[f]].append(score[f])
            for s,values in [(None,list(score.values())),*val.items()]:
                ss=s or 1
                lo,hi=interval(a,b,ss)
                need((6*lo,6*hi)==(min(values),max(values)),"binary/length extrema")
                l0,h0=relaxed(a,b,lambda x,y:qrels_bounds(n,x,y,ss))
                need(l0<=lo<=hi<=h0,"threshold sanity")
                stats["loose_intervals"]+=int(l0<lo or hi<h0)
                stats["exact_binary_or_size_checks"]+=1
                for x,y in [(a,b),(b,a)]:
                    rhs,ex=upper(x,y,ss)
                    need(min(map(len,ex))==ss and frozenset.union(*ex)==set(range(n)),
                         "invalid size witness")
            for (sizes,degrees),family in hist.items():
                values=[max(sa[g] for g in f)-max(sb[g] for g in f) for f in family]
                m=Margins(sizes,degrees)
                lo,hi=interval(a,b,margins=m)
                need((lo*6,hi*6)==(min(values),max(values)),"degree extrema")
                stats["exact_margins_checks"]+=1
    # Minimal strict example: the two pages have different optimal cutoffs.
    a,b=(2,1),(42,5)
    coupled=interval(a,b)
    free=relaxed(a,b,lambda x,y:qrels_bounds(2,x,y))
    need(free[0]<coupled[0]<coupled[1]<free[1],"strict witness")
    stats["strict_two_page_example"]=1
    return dict(stats)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    out=ROOT/"checks.json"
    d=test()
    raw=(json.dumps(d,indent=2,sort_keys=True)+"\n").encode()
    if args.write:
        out.write_bytes(raw)
    need(out.read_bytes()==raw,"independent check drift")
    print("PASS",d)
