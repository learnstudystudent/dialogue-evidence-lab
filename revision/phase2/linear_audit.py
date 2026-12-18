"""Direct-equation oracle. It does not use total effects or the cut identity."""
import argparse
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
from random import Random

from engine.linear import compile_linear, LinearPlan

def oracle(base, parents, topological, pins):
    now = {}
    for j in topological:
        now[j] = pins[j] if j in pins else base[j]+sum(
            c*(now[p]-base[p]) for p,c in parents[j].items())
    return now

def check(base, p, names, t, k, probes):
    plan = compile_linear(base,p,t,k)
    reduced = LinearPlan.from_json(plan.to_json())
    if reduced!=plan:
        raise AssertionError("serialization")
    for pins in probes:
        obs = oracle(base,p,names,pins)
        if reduced.apply(pins)!={u:obs[u] for u in t}:
            raise AssertionError((base,p,t,k,pins,reduced.apply(pins),obs))
    return plan.to_json(), tuple(tuple(obs[u] for u in t) for obs in (
        oracle(base,p,names,pins) for pins in probes))

def audit():
    counts = dict(ordered_graphs=0,plans=0,applications=0,random_rational_plans=0)
    for n in range(1,5):
        names = tuple("dcba"[:n])
        edges = tuple(combinations(names,2))
        base = {u:2*j-1 for j,u in enumerate(names)}
        for t in [(names[-1],),names] if n>1 else [names]:
            for k in range(1,n+1):
                probes = [{}]
                for size in range(1,k+1):
                    for subset in combinations(names,size):
                        for i in subset:
                            probes.append({u:base[u]+int(u==i) for u in subset})
                forward, reverse = {},{}
                for weights in product((-1,0,1),repeat=len(edges)):
                    p = {u:{} for u in names}
                    for (i,j),w in zip(edges,weights):
                        if w:
                            p[j][i] = w
                    key,value = check(base,p,names,t,k,probes)
                    if forward.setdefault(key,value)!=value or reverse.setdefault(value,key)!=key:
                        raise AssertionError("response quotient mismatch")
                    counts["plans"]+=1
                    counts["applications"]+=len(probes)
        counts["ordered_graphs"]+=3**len(edges)
    rand = Random(20261216)
    for _ in range(500):
        n = rand.randint(2,13)
        names = rand.sample([f"x{i}" for i in range(n)],n)
        base = {u:Q(rand.randint(-9,12),rand.randint(1,4)) for u in names}
        p = {u:{v:Q(rand.randint(-3,3),rand.randint(1,5)) for v in names[:i]
                if rand.random()<0.5} for i,u in enumerate(names)}
        t=rand.sample(names,rand.randint(1,n))
        k=rand.randint(1,n)
        probes = [{u:base[u]+rand.randint(-2,2) for u in rand.sample(names,rand.randint(0,k))}
                  for _ in range(8)]
        check(base,p,names,t,k,probes)
        counts["random_rational_plans"]+=1
        counts["applications"]+=len(probes)
    return counts

if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--out",type=Path)
    args=cli.parse_args()
    raw=json.dumps(audit(),indent=2)
    if args.out:
        args.out.write_text(raw+"\n",encoding="utf-8")
    print(raw)
