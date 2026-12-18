"""Independent direct replay of partial corrections, common edits and oracle answers."""
import argparse
from collections import Counter
from itertools import combinations,product
from math import inf
from random import Random

from engine.risk import calibration_risk,resolve,bottleneck
from engine.marked import Catalogue,replacement


def require(ok):
    if not ok:
        raise AssertionError("risk invariance failed")


def subsets(keys):
    return (s for r in range(len(keys)+1) for s in combinations(keys,r))


def apply(b,a,ts,p,u):
    x={}
    for j,base in b.items():
        val=u.get(j,p.get(j))
        if val is not None:
            x[j]=val
        else:
            x[j]=base+sum(w*(x[i]-b[i]) for i,w in a.get(j,{}).items())
    return tuple(x[t] for t in ts)


def sample(rng,counts):
    n=rng.randint(1,5)
    fields=rng.sample(list("abcde"),n)
    b={i:rng.randint(-2,2) for i in fields}
    a={i:{j:rng.choice((-2,-1,1,2)) for j in fields[:t] if rng.random()<.6} for t,i in enumerate(fields)}
    y={i:rng.choice((-7,0,1,5)) for i in fields if rng.random()<.57}
    p={i:rng.choice((-3,0,1,4)) for i in fields if rng.random()<.57}
    s={i:rng.choice((-1,.3,.7,.7,1)) for i in fields}
    f={i:rng.sample([-5,0,2,None],rng.randint(1,2)) for i in fields if rng.random()<.65}
    ts=rng.sample(fields,rng.randint(1,min(n,2)))
    err=[i for i in fields if y.get(i)!=p.get(i)]

    def hybrid(used):
        return {j:t[j] for j in fields for t in [p if j in used else y] if j in t}

    def all_commands(k):
        for selected in subsets(list(f)):
            if k is None or len(selected)<=k:
                for vals in product(*(f[j] for j in selected)):
                    yield dict(zip(selected,vals))

    for k in (0,1,None):
        risk=calibration_risk(b,a,ts,p,y,f,s,k)
        us=list(all_commands(k))
        def visible(bind):
            return tuple(apply(b,a,ts,bind,u) for u in us)
        target=visible(y)
        z=-inf
        for used in subsets(err):
            x=hybrid(used)
            if visible(x)!=target:
                z=max(z,min(s[i] for i in used))
            counts["direct_pairs"]+=len(us)
        require(risk.score==z and (z==-inf)==(risk.example is None))
        counts["settings"]+=1
        if z<max([s[i] for i in err]+[-inf]):
            counts["strict_improvements"]+=1
        for q in (-inf,-1,.3,.7,inf):
            asked=[]
            def reply(i):
                require(i not in asked and s[i]<=q)
                asked.append(i)
                return y.get(i)
            res=resolve(b,a,ts,p,f,s,q,reply,k=k,costs={i:rng.randint(0,3) for i in fields})
            used=[i for i in err if s[i]>q]
            result=visible(res["draft"])
            require(result==visible(hybrid(used)))
            if z<=q:
                require(result==target)
            if z>q and result==target:
                counts["conservative"]+=1
            if len(res["rounds"])>1:
                counts["rechecked"]+=1
            counts["policies"]+=1
            counts["answer_calls"]+=len(asked)


def counterexamples():
    # A higher threshold is not the same as arbitrary partial help.
    b=dict(a=0,b=0)
    a={"b":{"a":1}}
    y=dict(a=1,b=0)
    d=dict(a=0)
    s=dict(a=.9,b=.8)
    r=calibration_risk(b,a,["b"],d,y,{},s)
    require(r.score==.8)
    for q in (-inf,.8,.9):
        require(resolve(b,a,["b"],d,{},s,q,y.get)["outputs"]==dict(b=0))
    require(resolve(b,a,["b"],dict(a=1),{},s,-inf,y.get)["outputs"]==dict(b=1))
    # Answering "unpin b" makes a necessary.
    u=resolve(b,a,["b"],dict(a=0,b=0),{},s,inf,dict(a=1).get)
    require([z["fields"] for z in u["rounds"]]==[["b"],["a"]] and u["outputs"]==dict(b=1))
    # Keeping only one lexicographic bottleneck path can hide cancellation.
    data=[("S",False,1,{}),("B",True,-1,dict(S=1)),("A",True,1,{}),
          ("C",True,0,dict(A=1)),("D",True,0,dict(C=1)),("J",True,0,dict(B=1,D=1)),
          ("Z",True,0,dict(J=1))]
    opts=[replacement(i,i,private=role,at_base=value,parents=parents,price=0)
          for i,role,value,parents in data]
    c=Catalogue({a.site:0 for a in opts},{},["Z"],opts)
    z=bottleneck(c,dict(A=.99,B=.8,C=.99,D=.99,J=.99,Z=.2),1)
    require(z.score==.2 and z.example.chain==("B","J","Z"))
    require(c.compare(["S","B","J","Z"])==({"Z":0},{"Z":0}))
    return dict(conservative=r.score,rounds=u["rounds"],witness=z.example.as_dict())


def result(full=False):
    rng=Random(137993)
    counts=Counter()
    for _ in range(500 if full else 25):
        sample(rng,counts)
    return dict(counts=counts,examples=counterexamples())


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--full",action="store_true")
    print(result(p.parse_args().full))
