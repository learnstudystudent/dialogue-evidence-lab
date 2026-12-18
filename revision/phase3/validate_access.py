"""Independent finite verification of the budget/access dichotomy and certificates."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
import json
from engine.marked import Catalogue,replacement
from engine.access import minimum_with_budget,PartialAccess,bounded_confirmations,verify_bounds
from engine.confirm import verify
from .validate_marked import solve
from .validate_confirm import all_subsets


def check(order,b,edges,targets,options,costs,full_access,cnt):
    flat=[a for actions in options for a in actions]
    cat=Catalogue(b,edges,targets,flat)
    bad={}
    for choices in product(*[[None]+actions for actions in options]):
        cnt["action_sets"]+=1
        chosen=[a for a in choices if a is not None]
        p,q=solve(order,b,edges,targets,chosen)
        if p!=q:
            private=frozenset(a.site for a in chosen if a.private)
            shared=len(chosen)-len(private)
            bad[private]=min(shared,bad.get(private,shared))
    cnt["families"]+=1
    for k in range(len(order)+1):
        best=None
        harmful=[s for s,m in bad.items() if m<=k]
        for ask in all_subsets(sorted(costs)):
            cnt["confirmation_sets"]+=1
            if all(ask.intersection(h) for h in harmful):
                price=sum(costs[j] for j in ask)
                best=min(best,price) if best is not None else price
        cnt["instances"]+=1
        try:
            out=minimum_with_budget(cat,k,costs=costs)
        except PartialAccess:
            if full_access or k==0 or k>=len(order):
                raise
            cnt["restricted"]+=1
            initial=bounded_confirmations(cat,k,costs=costs)
            if not (initial.lower<=best<=initial.cost<=(k+1)*best and
                    verify_bounds(cat,k,initial,costs=costs)):
                raise AssertionError(("bad approximation",initial,best))
            cnt["loose"]+=int(initial.cost>best)
            cnt["uncertified_initially"]+=int(not initial.exact)
            for cap in (1,None):
                ans=bounded_confirmations(cat,k,costs=costs,search_nodes=cap)
                if (not verify_bounds(cat,k,ans,costs=costs) or
                    not ans.lower<=best<=ans.cost<=initial.cost or
                    cap is None and (ans.cost!=best or not ans.exact) or
                    ans.exact and best!=ans.cost):
                    raise AssertionError(("bad bounded search",ans,best,cap))
            continue
        if out.cost!=best or not verify(cat,out,costs=costs,max_shared=k):
            raise AssertionError(("wrong access cut",cat.stats,k,out,best,edges,options))
        if not all(set(out.fields)&h for h in harmful):
            raise AssertionError("non-covering cut")
        cnt["exact_polynomial"]+=1
        cnt["true_challenges"]+=len(out.packing)


def full_cases(full):
    rng=Random(728165)
    stats=Counter()
    for run in range(300 if full else 28):
        n=rng.randint(2,5)
        order=rng.sample(list("abcde"),n)
        b={j:rng.randrange(-2,3) for j in order}
        def ps(k):
            return {i:rng.choice((1,-1,2,F(1,3))) for i in order[:k] if rng.random()<.6}
        edges={j:ps(k) for k,j in enumerate(order)}
        targets=rng.sample(order,rng.randint(1,min(2,n)))
        opts=[]
        for i,j in enumerate(order):
            row=[replacement("P"+j,j,private=True,at_base=rng.choice([b[j],b[j],0,1]),parents=ps(i)),
                 replacement("U"+j,j,private=False,at_base=b[j]+1,parents=ps(i))]
            if rng.random()<.3:
                row.append(replacement("other"+j,j,private=rng.random()<.5,at_base=b[j],parents=ps(i)))
            opts.append(row)
        costs={j:F(rng.randint(0,4),rng.randint(1,3)) for j in order}
        check(order,b,edges,targets,opts,costs,True,stats)
    return dict(stats)


def partial_cases(full):
    rng=Random(24828)
    stats=Counter()
    for run in range(360 if full else 40):
        n=rng.randint(3,6)
        order=rng.sample(list("abcdef"),n)
        b=dict.fromkeys(order,0)
        def ps(k):
            return {i:rng.choice((1,1,-1,2)) for i in order[:k] if rng.random()<.5}
        edges={j:ps(i) if rng.random()<.5 else {} for i,j in enumerate(order)}
        options=[]
        for i,j in enumerate(order):
            opts=[replacement("P"+j,j,private=True,at_base=int(rng.random()<.3),parents=ps(i))]
            if rng.random()<.65:
                opts.append(replacement("U"+j,j,private=False,at_base=int(rng.random()<.4),parents=ps(i)))
            options.append(opts)
        costs={j:F(rng.randint(1,4),rng.randint(1,3)) for j in order}
        check(order,b,edges,[order[-1]],options,costs,False,stats)
    return dict(stats)


def vertex_cover_instance(groups,edges,k):
    A,B,C=groups
    u=["u"+str(i) for i in range(k)]
    order=u+list(A)+list(B)+list(C)+["v","t"]
    base=dict.fromkeys(order,0)
    parents={j:{} for j in order}
    parents["t"]={j:1 for j in list(C)+["v"]}
    opts=[]
    for h,x in enumerate(u):
        opts.append([replacement(x,x,private=False,at_base=int(h==0),parents={} if not h else {u[h-1]:1})])
    for group in groups:
        for j in group:
            deps={i:1 for i,f in edges if f==j}
            if j in B:
                deps[u[-1]]=1
            opts.append([replacement(j,j,private=True,at_base=int(j in A),parents=deps)])
    opts.append([replacement("v","v",private=False,at_base=0,parents={j:1 for j in B})])
    opts.append([])
    return order,base,parents,["t"],opts


def cover(full):
    stats=Counter()
    groups=[["a"],["b","d"],["c"]]
    pairs=[(i,j) for h,g in enumerate(groups) for e in groups[h+1:] for i in g for j in e]
    vertices=sorted(sum(groups,[]))
    for k in ([1,2,3] if full else [1]):
        for mask in product((0,1),repeat=len(pairs)):
            edges=[e for e,bit in zip(pairs,mask) if bit]
            args=vertex_cover_instance(groups,edges,k)
            prices={i:1 for i in vertices}
            check(*args,prices,False,stats)
            order,b,g,t,opts=args
            cat=Catalogue(b,g,t,[a for row in opts for a in row])
            opt=bounded_confirmations(cat,k,search_nodes=None)
            cover_cost=min(len(ask) for ask in all_subsets(vertices) if all(i in ask or j in ask for i,j in edges))
            if cover_cost!=opt.cost or not opt.exact:
                raise AssertionError(("reduction failed",k,edges,opt))
            stats["vertex_cover"]+=1
    return dict(stats)


def result(full=False):
    return dict(full=full,complete=full_cases(full),partial=partial_cases(full),cover=cover(full))


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--full",action="store_true")
    print(json.dumps(result(ap.parse_args().full),indent=2,sort_keys=True))
