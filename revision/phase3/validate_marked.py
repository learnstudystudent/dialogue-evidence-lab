"""Direct, independent equation oracle for the marked-path algorithm."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import argparse
import json
import random
from engine.marked import Catalogue,replacement,dialogue_catalogue
from engine.coverage import SetAudit,cutoff


def solve(order,b,parents,targets,selected):
    chosen={a.site:a for a in selected}
    def go(candidate):
        live={}
        for j in order:
            if j in chosen and (candidate or not chosen[j].private):
                action=chosen[j]
                start=action.at_base
                terms=dict(action.parents)
            else:
                start=b[j]
                terms=parents[j]
            for k in terms:
                start+=terms[k]*(live[k]-b[k])
            live[j]=start
        return {t:live[t] for t in targets}
    return go(False),go(True)


def check(order,b,parents,targets,options,stats):
    catalogue=Catalogue(b,parents,targets,[a for site in options for a in site])
    best={}
    marked=[]
    hit={}
    feasible=0
    for c in product(*[[None]+o for o in options]):
        feasible+=1
        subset=tuple(i for i in c if i is not None)
        keys=frozenset(a.key for a in subset)
        left,right=solve(order,b,parents,targets,subset)
        if left==right:
            continue
        price=sum(a.price for a in subset)
        n=sum(not a.private for a in subset)
        for limit in range(n,len(order)+1):
            key=(price,len(keys))
            best[limit]=min(best.get(limit,key),key)
        marked.append(keys)
        hit[keys]=(left,right)
    if feasible!=catalogue.stats["choices"]:
        raise AssertionError("catalogue count")
    stats["configurations"]+=feasible
    stats["models"]+=1
    stats["distinguishing_configurations"]+=len(hit)
    for k in [None]+list(range(len(order)+1)):
        stats["optimizations"]+=1
        w=catalogue.cheapest(max_shared=k)
        target=best.get(len(order) if k is None else k)
        if target is None:
            if w is not None:
                raise AssertionError("spurious witness")
            stats["impossible"]+=1
            continue
        if w is None or (w.price,len(w.chain))!=target:
            raise AssertionError(("wrong cost",w,target,order,b,parents,targets,options,k))
        S=frozenset(w.chain)
        if (S not in hit or not w.private or k is not None and len(w.shared)>k
            or hit[S]!=(dict(w.nominal),dict(w.candidate)) or any(m<S for m in marked)):
            raise AssertionError(("wrong direct solution",w))
        r=F(1)
        for v in w.factors:
            r*=v
        if not r or hit[S][1][w.target]-hit[S][0][w.target]!=r:
            raise AssertionError(("bad product",w))
        stats["width_"+str(len(S))]+=1
        stats["both_roles"]+=bool(w.shared)
        stats["zero_price"]+=w.price==0


def all_three(full):
    counts=Counter()
    order=tuple("abc")
    b=dict.fromkeys(order,0)
    for p,q,r in product((-1,0,1),repeat=3):
        edges={"a":{},"b":{"a":p},"c":{"a":q,"b":r}}
        for mask in product((False,True),repeat=3):
            for starts in product((-1,0,1) if full else (0,1),repeat=3):
                actions=[[replacement("e"+j,j,private=flag,at_base=x,price=w)]
                     for j,x,flag,w in zip(order,starts,mask,(0,1,2))]
                check(order,b,edges,["c"],actions,counts)
    return dict(counts)


def varied(full):
    rng=random.Random(7290)
    stats=Counter()
    for _ in range(450 if full else 45):
        n=rng.randint(2,6)
        order=rng.sample(list("abcdef"),n)
        def cols(i):
            return {j:rng.choice((-2,-1,F(-1,2),1,2)) for j in order[:i] if rng.random()<.55}
        edges={j:cols(i) for i,j in enumerate(order)}
        b={j:rng.randint(-2,2) for j in order}
        targets=rng.sample(order,rng.randint(1,min(n,3)))
        options=[]
        for i,j in enumerate(order):
            site=[]
            for a in range(rng.randint(1,3)):
                site.append(replacement(j+str(a),j,private=rng.random()<.48,
                  at_base=rng.choice((b[j],b[j],F(1,3),0,1,-1)),
                  parents=cols(i),price=F(rng.randint(0,4),rng.choice((1,2,3)))))
            options.append(site)
        check(order,b,edges,targets,options,stats)
    return dict(stats)


def dialogue(full):
    stats=Counter()
    rng=random.Random(29231)
    for run in range(200 if full else 20):
        order=rng.sample(list("abcde"),rng.randint(2,5))
        base={i:rng.randint(-2,2) for i in order}
        original={j:{i:rng.choice((-1,1,2)) for i in order[:pos] if rng.random()<.6}
                      for pos,j in enumerate(order)}
        draft={j:rng.randrange(3) for j in order if rng.random()<.55}
        goals=rng.sample(order,rng.randint(1,min(2,len(order))))
        options=[{j:{rng.choice((None,0,3)):rng.randrange(4)} for j in order} for _ in (0,1)]
        cat=dialogue_catalogue(base,original,draft,goals,*options)
        labels=[]
        for role,which in zip(("P","U"),options):
            labels.append({j:(role+":"+j+":"+("release" if v is None else str(v)),v)
                       for j,d in which.items() for v in d})
        def eval_pins(pins):
            y={}
            for j in order:
                y[j]=pins[j] if j in pins else base[j]+sum(
                     w*(y[i]-base[i]) for i,w in original[j].items())
            return {j:y[j] for j in goals}
        best=None
        for switches in product((0,1,2),repeat=len(order)):
            pins=[draft.copy(),draft.copy()]
            keys=[]
            cost=0
            for j,sw in zip(order,switches):
                if sw==0:
                    continue
                key,v=labels[sw-1][j]
                keys.append(key)
                cost+=options[sw-1][j][v]
                for side in (pins[1:] if sw==1 else pins):
                    if v is None:
                        side.pop(j,None)
                    else:
                        side[j]=v
            pair=tuple(map(eval_pins,pins))
            if cat.compare(keys)!=pair:
                raise AssertionError("release or original-coordinate mismatch")
            if pair[0]!=pair[1]:
                candidate=(cost,len(keys))
                best=min(best,candidate) if best is not None else candidate
            stats["configurations"]+=1
        trial=cat.cheapest()
        if (None if trial is None else (trial.price,len(trial.chain)))!=best:
            raise AssertionError("dialogue cost")
        stats["models"]+=1
    return dict(stats)


def long_chain(n):
    names=tuple("x%03d"%i for i in range(n))+("readout",)
    parents={j:{i:(-1)**(k-a-1) for a,i in enumerate(names[:k])} for k,j in enumerate(names)}
    # One private source, all remaining edits are prescribed zeros. Although
    # the direct graph is dense, the strict total effect is the unit chain.
    cat=Catalogue(dict.fromkeys(names,0),parents,["readout"],[
       replacement(i,i,private=k==0,at_base=int(k==0),price=int(k==0)) for k,i in enumerate(names[:-1])])
    w=cat.cheapest()
    if (not w or len(w.chain)!=n or w.price!=1 or cat.cheapest(max_shared=n-2) is not None or
            cat.stats["choices"]!=2**n):
        raise AssertionError(w)
    return dict(**cat.stats,min_width=len(w.chain),witness_price=int(w.price),
                difference=int(dict(w.candidate)["readout"]-dict(w.nominal)["readout"]))


def envelope(full):
    rng=random.Random(228)
    count=0
    for n in range(1,11 if full else 7):
        names=tuple("x"+str(i) for i in range(n))
        for _ in range(30):
            def pick(): return frozenset(i for i in names if rng.random()<.5)
            top=pick()
            gold=top if rng.random()<.5 else pick()
            cp=SetAudit(names,top,tuple(rng.randint(0,5)/7 for i in names),.95)
            outcomes=[]
            for bits in product((False,True),repeat=n):
                d={j for j,bit in zip(names,bits) if bit}
                if d!=gold:
                    outcomes.append(cp.score(d))
                count+=1
            if cp.worst_wrong(gold)!=max(outcomes):
                raise AssertionError("wrong global envelope")
    if cutoff([1]*9,.1)!=1 or cutoff([1]*8,.1)!=float("inf"):
        raise AssertionError("wrong finite sample quantile")
    return count


def negative():
    f=replacement("flip","b",private=True,at_base=0,parents={"a":1},price=0)
    g=replacement("undo","b",private=False,at_base=1)
    h=replacement("back","a",private=False,at_base=2,parents={"b":1})
    make=lambda opts:Catalogue({"a":0,"b":0},{},["b"],opts)
    tests=[lambda:replacement("f","a",private=0,at_base=0),
        lambda:replacement("f","a",private=True,at_base=0,price=-1),
        lambda:make([f,h]),lambda:make([f,f]),lambda:make([f,g]).compare(["flip","undo"]),
        lambda:make([f]).compare(["no"]),lambda:make([g]).cheapest(max_shared=-1),
        lambda:make([g]).cheapest(max_shared=True)]
    for call in tests:
        try:
            call()
        except ValueError:
            continue
        raise AssertionError("bad input accepted")
    return len(tests)


def result(full=False):
    return dict(full=full,invalid=negative(),exhaustive=all_three(full),random=varied(full),
           dialogue=dialogue(full),chain=long_chain(64 if full else 12),envelopes=envelope(full))


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--full",action="store_true")
    print(json.dumps(result(ap.parse_args().full),indent=2,sort_keys=True))
