"""Check minimum confirmations by independent enumeration of ALL test sets."""
import argparse
from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations, product
import json
import random
from engine.marked import Catalogue,replacement,dialogue_catalogue
from engine.confirm import Challenge,Confirmation,minimum_confirmations,verify
from .validate_marked import solve


def all_subsets(items):
    for k in range(len(items)+1):
        for s in combinations(items,k):
            yield set(s)


def reference(order,b,parents,targets,options):
    harm=[]
    count=0
    for picked in product(*[[None]+row for row in options]):
        count+=1
        seq=tuple(a for a in picked if a is not None)
        p,q=solve(order,b,parents,targets,seq)
        if p!=q:
            harm.append(frozenset(a.site for a in seq if a.private))
    return set(harm),count


def check(order,b,parents,targets,options,prices,cnt):
    cat=Catalogue(b,parents,targets,[a for row in options for a in row])
    sets,n=reference(order,b,parents,targets,options)
    cnt["families"]+=1
    cnt["joint_configs"]+=n
    cnt["distinct_harmful_private_sets"]+=len(sets)
    for charge in prices:
        expected=None
        for block in all_subsets(sorted(charge)):
            cnt["confirmation_sets"]+=1
            if all(h&block for h in sets):
                cost=sum(charge[j] for j in block)
                expected=cost if expected is None else min(expected,cost)
        cert=minimum_confirmations(cat,costs=charge)
        if cert.cost!=expected or not verify(cat,cert,costs=charge):
            raise AssertionError((order,b,parents,targets,options,charge,expected,cert))
        if not all(set(cert.fields)&h for h in sets):
            raise AssertionError(("unresolved",sets,cert))
        if verify(cat,replace(cert,cost=cert.cost+1),costs=charge):
            raise AssertionError("accepted forged price")
        if cert.packing:
            if verify(cat,replace(cert,packing=cert.packing[1:]),costs=charge):
                raise AssertionError("accepted incomplete proof")
            example=cert.packing[0]
            fake=(replace(example,chain=()),)+cert.packing[1:]
            if verify(cat,replace(cert,packing=fake),costs=charge):
                raise AssertionError("accepted fake test")
        cnt["instances"]+=1
        cnt["strictly_cheaper_than_all"]+=int(cert.cost<sum(charge.values()))
        cnt["packed_true_tests"]+=len(cert.packing)
        cnt["positive"]+=int(bool(cert.cost))


def tiny(full):
    stats=Counter()
    topo=tuple("abc")
    b=dict.fromkeys(topo,0)
    for p,q,r in product((0,1,-1),repeat=3):
        edges={"a":{},"b":{"a":p},"c":{"a":q,"b":r}}
        for mask in product((False,True),repeat=3):
            for starts in product((-1,0,1) if full else (0,1),repeat=3):
                opts=[[replacement("e"+j,j,private=flag,at_base=x)]
                     for j,x,flag in zip(topo,starts,mask)]
                fields=[j for j,flag in zip(topo,mask) if flag]
                check(topo,b,edges,["c"],opts,
                      [dict.fromkeys(fields,1),{j:{"a":0,"b":F(2,3),"c":2}[j] for j in fields}],stats)
    return dict(stats)


def varied(full):
    rng=random.Random(8276)
    stats=Counter()
    for _ in range(450 if full else 40):
        n=rng.randint(2,6)
        order=rng.sample(list("abcdef"),n)
        def ps(i):
            return {k:rng.choice((-2,-1,F(-2,3),1,2)) for k in order[:i] if rng.random()<.52}
        parents={j:ps(i) for i,j in enumerate(order)}
        b={j:rng.randint(-2,2) for j in order}
        targets=rng.sample(order,rng.randint(1,min(2,n)))
        opts=[]
        for i,j in enumerate(order):
            actions=[]
            for a in range(rng.randint(1,3)):
                actions.append(replacement(j+str(a),j,private=rng.random()<.65,
                   at_base=rng.choice((b[j],b[j],F(1,3),0,1,-1)),
                   parents=ps(i),price=rng.randint(0,3)))
            opts.append(actions)
        sites=sorted({a.site for seq in opts for a in seq if a.private})
        charge={j:F(rng.randrange(0,5),rng.randrange(1,4)) for j in sites}
        check(order,b,parents,targets,opts,[dict.fromkeys(sites,1),charge],stats)
    return dict(stats)


def bottleneck(n):
    roots=["f"+str(i) for i in range(n)]
    b=dict.fromkeys(roots+["gate","t"],0)
    parents={"gate":dict.fromkeys(roots,1),"t":{"gate":1}}
    alt={j:{1:1} for j in roots}|{"gate":{None:1}}
    def case(future):
        return dialogue_catalogue(b,parents,{"gate":0},["t"],alt,future)
    restricted=case({})
    open_gate=case({"gate":{None:0}})
    a=minimum_confirmations(restricted)
    c=minimum_confirmations(open_gate)
    costs={"gate":F(n+1,2)}|{j:F(1,2) for j in roots}
    d=minimum_confirmations(restricted,costs=costs)
    if (a.fields!=("gate",) or a.cost!=1 or c.cost!=n or set(c.fields)!=set(roots)
              or d.cost!=F(n,2) or set(d.fields)!=set(roots)):
        raise AssertionError((a,c,d))
    if verify(restricted,Confirmation((),F(),())):
        raise AssertionError("accepted false empty cut")
    return dict(n=n,choices=restricted.stats["choices"],fixed_gate=int(a.cost),
                with_public_release=int(c.cost),weighted=str(d.cost),
                unit_dual_paths=len(c.packing))


def result(full=False):
    return {"full":full,"tiny":tiny(full),"varied":varied(full),
            "bottleneck":bottleneck(64 if full else 10)}


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--full",action="store_true")
    print(json.dumps(result(ap.parse_args().full),indent=2,sort_keys=True))
