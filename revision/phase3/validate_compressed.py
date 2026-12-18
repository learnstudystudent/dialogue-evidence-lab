"""Verify the parameterized algorithm against direct enumeration, without graphs."""
import argparse
from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
import json
from random import Random
from engine.compressed import compressed_confirmations,verify_exact
from engine.access import PartialAccess
from engine.marked import replacement,Catalogue
from .validate_marked import solve
from .validate_confirm import all_subsets
from .validate_access import vertex_cover_instance


def check(order,base,edges,ts,options,cost,stats,expect_easy=False,budgets=None):
    cat=Catalogue(base,edges,ts,[a for row in options for a in row])
    bad={}
    for subs in product(*[[None]+row for row in options]):
        stats["configurations"]+=1
        actions=[x for x in subs if x is not None]
        l,r=solve(order,base,edges,ts,actions)
        if l!=r:
            sites=frozenset(a.site for a in actions if a.private)
            shared=len(actions)-len(sites)
            bad[sites]=min(bad.get(sites,shared),shared)
    stats["models"]+=1
    for k in (range(len(order)+1) if budgets is None else budgets):
        harms=[d for d in bad if bad[d]<=k]
        opt=None
        for ask in all_subsets(sorted(cost)):
            stats["confirmation_sets"]+=1
            if all(ask&h for h in harms):
                value=sum(cost[i] for i in ask)
                opt=value if opt is None else min(opt,value)
        out=compressed_confirmations(cat,k,costs=cost,max_exceptions=None,variant="xi")
        old=compressed_confirmations(cat,k,costs=cost,max_exceptions=None,variant="delta")
        if old.cost!=out.cost or not set(out.exceptions)<=set(old.exceptions):
            raise AssertionError(("contraction disagreement",old,out))
        stats["delta_branches"]+=len(old.proofs)
        stats["xi_strict"]+=int(len(old.proofs)>len(out.proofs))
        if (out.cost!=opt or not all(set(out.fields)&h for h in harms)
                  or not verify_exact(cat,k,out,costs=cost) or expect_easy and out.exceptions):
            raise AssertionError((order,base,edges,options,k,cost,opt,out))
        if verify_exact(cat,k,replace(out,proofs=out.proofs[1:]),costs=cost):
            raise AssertionError("missing branch undetected")
        if verify_exact(cat,k,replace(out,cost=out.cost+1),costs=cost):
            raise AssertionError("false cost undetected")
        stats["budgets"]+=1
        stats["h_"+str(len(out.exceptions))]+=1
        stats["branches"]+=len(out.proofs)
        stats["impossible"]+=sum(bool(b.impossible) for b in out.proofs)
        stats["packed_tests"]+=sum(len(b.tests) for b in out.proofs)


def varied(full,reactivatable):
    rng=Random(926014+int(reactivatable))
    stats=Counter()
    for _ in range(450 if full else 35):
        n=rng.randint(2,6)
        order=rng.sample(list("abcdef"),n)
        b={j:rng.choice([0,0,0,1]) for j in order}
        def ps(i):
            return {j:rng.choice([-1,F(1,2),1,2]) for j in order[:i] if rng.random()<.55}
        edges={j:ps(i) if rng.random()<.35 else {} for i,j in enumerate(order)}
        options=[]
        for i,j in enumerate(order):
            row=[]
            if rng.random()<.74:
                row.append(replacement(j+"p",j,private=True,at_base=b[j]+int(rng.random()<.35),parents=ps(i)))
                if rng.random()<.12:
                    row.append(replacement(j+"r",j,private=True,at_base=b[j],parents=ps(i)))
            if not row or reactivatable or rng.random()<.5:
                move=(reactivatable and bool(row)) or rng.random()<.2
                row.append(replacement(j+"u",j,private=False,at_base=b[j]+int(move),parents=ps(i)))
            options.append(row)
        price={a.site:F(rng.randrange(0,6),rng.randint(1,3)) for row in options for a in row if a.private}
        check(order,b,edges,rng.sample(order,rng.randint(1,min(n,2))),options,price,stats,reactivatable)
    return dict(stats)


def covers(full):
    groups=[["a","x"],["b","y"],["c"]]
    arcs=[(a,b) for k,g in enumerate(groups) for h in groups[k+1:] for a in g for b in h]
    stats=Counter()
    for k in ([1,2,3] if full else [1]):
        for mask in product((False,True),repeat=len(arcs)):
            if not full and sum(mask) not in (0,1,7,8):
                continue
            edges=[e for e,v in zip(arcs,mask) if v]
            args=vertex_cover_instance(groups,edges,k)
            check(*args,dict.fromkeys(sum(groups,[]),1),stats,budgets=[k])
    return dict(stats)


def boundary():
    # Every shared suffix from q is impossible, but a suffix with a remaining
    # private j is free. Using d_q in place of delta_q would lose this path.
    order=["u","i","q","j"]
    b=dict.fromkeys(order,0)
    actions=[replacement(j,j,private=(j!="u"),at_base=int(j=="u"),
        parents={} if n==0 else {order[n-1]:1}) for n,j in enumerate(order)]
    cat=Catalogue(b,{},["j"],actions)
    cert=compressed_confirmations(cat,1,variant="delta")
    fast=compressed_confirmations(cat,1,variant="xi")
    if fast.cost!=1 or fast.exceptions:
        raise AssertionError(fast)
    if cert.cost!=1 or set(cert.exceptions)!={"i","q"}:
        raise AssertionError(cert)
    try:
        compressed_confirmations(cat,1,max_exceptions=1,variant="delta")
    except PartialAccess:
        pass
    else:
        raise AssertionError("cap ignored")
    return dict(xi=fast.as_dict(),delta=cert.as_dict())


def result(full=False):
    return dict(full=full,activation=varied(full,True),restricted=varied(full,False),
                vertex_cover=covers(full),counterexample=boundary())


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--full",action="store_true")
    print(json.dumps(result(ap.parse_args().full),indent=2,sort_keys=True))
