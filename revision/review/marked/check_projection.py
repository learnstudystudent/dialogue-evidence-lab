"""Small independent checks for the algebra examples and unrestricted confirmations."""
from argparse import ArgumentParser
from itertools import permutations, product
import json
from pathlib import Path
from random import Random

if __package__:
    from .check_confirm import run, term_sum, whole_family, require
else:
    from check_confirm import run, term_sum, whole_family, require


def projection_checks():
    # Evaluate the actual systems in ALGEBRA.md on all Boolean assignments.
    rows = [(0,[])]*3+[(0,[(0,1),(1,1),(2,1)])]
    options = [(1,[]),(1,[(0,1)]),(1,[(0,2),(1,1)])]
    g = {}
    for mask in range(8):
        choices = {i:o for i,o in enumerate(options) if mask>>i&1}
        shared = {i:o for i,o in choices.items() if i==1}
        delta = run(rows,choices)[-1]-run(rows,shared)[-1]
        g[mask] = delta-sum(v for k,v in g.items() if k&mask==k)
    require(list(g.values())==[0,1,0,1,1,2,1,1],g)
    orders3 = 0
    for i,j,k in permutations([1,2,4]):
        require(g[i|j]*g[j|k] != g[i|j|k]*g[j])
        orders3 += 1
    # Boolean truth table of the second polynomial. The middle two positions
    # cannot retain their pair and simultaneously lose both singleton terms.
    h = {}
    for mask in range(16):
        n = mask.bit_count()
        value = 2**n-1-n
        h[mask] = value-sum(v for k,v in h.items() if k&mask==k)
        require(h[mask] == int(n>=2))
    orders4 = 0
    for i,j,k,l in permutations([1,2,4,8]):
        require(h[i|j] and h[j|k] and h[k|l] and not h[j] and not h[k])
        orders4 += 1
    return dict(boolean_evaluations=24, excluded_three_orders=orders3, excluded_four_orders=orders4)


def arbitrary_menus():
    # Compare direct two-world responses with private-only compressed connectivity.
    rng = Random(1812)
    cases = configurations = decisions = no_activation = 0
    for sample in range(320):
        n = sample%5+1
        target = rng.randrange(n) if sample%4==0 else n-1
        def row(j):
            return rng.randint(-1,1),[(i,rng.randint(-1,1)) for i in range(j)]
        rules = [row(i) for i in range(n)]
        p = [[row(i) for _ in range(rng.randint(1,2))] for i in range(n)]
        u = [[row(i) for _ in range(rng.randint(0,2))] for i in range(n)]
        b = run(rules,{})
        options = [[(0,None)]+[(1,x) for x in p[i]]+[(2,x) for x in u[i]] for i in range(n)]
        witnesses = [None]*(1<<n)
        for choices in product(*options):
            assigned = {i:x for i,(kind,x) in enumerate(choices) if kind}
            public = {i:x for i,(kind,x) in enumerate(choices) if kind==2}
            if run(rules,assigned)[target]!=run(rules,public)[target]:
                bits = sum(1<<i for i,(kind,x) in enumerate(choices) if kind==1)
                witnesses[bits] = 0
            configurations += 1
        actual = whole_family(witnesses,n,n)
        # A local finite-difference query at an upstream site tests whether
        # a particular action admits a transition from that site.
        shifted = [run(rules,{i:(b[i]+1,[])}) for i in range(n)]
        if any(not any(term_sum(b,x)!=b[i] for x in u[i]) for i in range(n)):
            no_activation += 1

        def edge(i,j,catalog):
            if i==-1:
                return any(term_sum(b,x)!=b[j] for x in catalog[j])
            return any((term_sum(shifted[i],x)-term_sum(b,x)) != shifted[i][j]-b[j]
                       for x in catalog[j])

        # Each segment consists of shared transitions followed by a single
        # private transition or an output. The source is -1, the sink is n.
        segments = {}
        for i in range(-1,n):
            reach = {i}
            for j in range(i+1,n):
                if any(edge(r,j,u) for r in reach):
                    reach.add(j)
            nxt = {j for j in range(i+1,n) if any(edge(r,j,p) for r in reach if r<j)}
            if i>=0 and any(shifted[r][target]!=b[target] for r in reach):
                nxt.add(n)
            segments[i] = nxt
        cut_sets = set()
        for deleted in range(1<<n):
            reachable = set(segments[-1])
            for j in range(n):
                if j in reachable and not (deleted>>j&1):
                    reachable.update(segments[j])
            if n not in reachable:
                cut_sets.add(deleted)
            decisions += 1
        require(actual==cut_sets, cases, actual, cut_sets)
        cases += 1
    return dict(systems=cases, without_global_activation=no_activation,
                configurations=configurations, confirmation_sets=decisions)


if __name__=="__main__":
    parser = ArgumentParser()
    parser.add_argument("--out",type=Path)
    args = parser.parse_args()
    result = json.dumps(dict(algebra=projection_checks(),unbounded=arbitrary_menus()),indent=2)+"\n"
    print(result)
    if args.out:
        args.out.write_text(result,encoding="utf-8")
