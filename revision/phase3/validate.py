"""Independent finite checks. No matrix, reachability or cut formula in the oracle."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product, permutations
import argparse
import json
import random
from engine.separator import separate, minimal_supports, world


def subs(names):
    for k in range(len(names)+1):
        yield from combinations(names,k)


def direct(model, edits):
    order, base, parents, pins = model
    y = {}
    for j in order:
        if j in edits:
            y[j] = edits[j]
        elif j in pins:
            y[j] = pins[j]
        else:
            y[j] = base[j]+sum(w*(y[i]-base[i]) for i,w in parents.get(j,{}).items())
    return y


def assignments(fields,levels):
    for S in subs(fields):
        for z in product(*(levels[i] for i in S)):
            yield frozenset(S),dict(zip(S,z))


def truth(a,b,allowed,levels):
    # All legal simultaneous settings, including the empty assignment.
    out = []
    for s,ed in assignments(allowed,levels):
        p,q = direct(a,ed),direct(b,ed)
        out.append((s,{i for i in p if p[i]!=q[i]}))
    return out


def check(a,b,allowed,levels,prices,groups,counts):
    ua,ub = world(*a[1:]),world(*b[1:])
    tbl = truth(a,b,allowed,levels)
    counts['joint_settings'] += len(tbl)
    for targets in groups:
        counts['instances'] += 1
        goal=set(targets)
        expected=set()
        for s,m in tbl:
            if goal&m and not any(x<=s for x in expected):
                expected.add(s)
        got=minimal_supports(ua,ub,targets,editable=allowed)
        w=separate(ua,ub,targets,editable=allowed,costs=prices,levels=levels)
        if set(got)!=expected or len(set(got))!=len(got):
            raise AssertionError(("antichain",a,b,targets,allowed,expected,got))
        if not expected:
            if w is not None:
                raise AssertionError(("spurious",a,b,targets,w))
            counts['invisible']+=1
            continue
        best=min((sum(prices[i] for i in s),len(s)) for s in expected)
        if w is None or w.support not in expected or (w.cost,len(w.support))!=best:
            raise AssertionError(("not cheapest",a,b,targets,expected,prices,w))
        if w.cost!=sum(prices[i] for i in w.support):
            raise AssertionError("wrong stated price")
        e=dict(w.assignments)
        p,q=direct(a,e),direct(b,e)
        if (set(e)-set(allowed) or any(v not in levels[i] for i,v in e.items())
                or dict(w.left)!={t:p[t] for t in goal} or dict(w.right)!={t:q[t] for t in goal}
                or p[w.path[-1]]==q[w.path[-1]] or w.path[-1] not in goal):
            raise AssertionError(("wrong replay",a,b,targets,w,p,q))
        counts["width_"+str(len(w.support))]+=1
        counts["trials_"+str(w.trials)]+=1
        counts["kind_"+w.kind]+=1
        counts['several_minimal']+=int(len(expected)>1)
        counts['masking_superset']+=int(any(any(x<s for x in expected) and not (goal&m) for s,m in tbl))


def all_dags(names):
    seen=set()
    for order in permutations(names):
        arcs=list(combinations(order,2))
        for weights in product((-1,0,1),repeat=len(arcs)):
            rep=tuple(sorted((i,j,w) for (i,j),w in zip(arcs,weights) if w))
            if rep in seen:
                continue
            seen.add(rep)
            g={j:{} for j in names}
            for i,j,w in rep:
                g[j][i]=w
            yield order,g


def small(full):
    counts=Counter()
    vs=tuple("abc")
    dag=list(all_dags(vs))
    counts["graphs"]=len(dag)
    b=dict.fromkeys(vs,0)
    levels=dict.fromkeys(vs,(0,1))
    prices=dict(a=0,b=2,c=F(1,3))
    for x,(order,g) in enumerate(dag):
        if not full and x>=4:
            break
        for y,(other,h) in enumerate(dag[x:],x):
            a=order,b,g,{}
            check(a,(other,b,h,{}),vs,levels,prices,list(subs(vs))[1:],counts)
            # Different baselines, locks, two nonbinary levels and pins; seeded
            # permutations cover all 8 availability patterns, not all combinations.
            c={i:(x*7+y*5+n)%3-1 for n,i in enumerate(vs)}
            locked=[i for n,i in enumerate(vs) if (x+3*y)&(1<<n)]
            allow=[i for i in vs if i not in locked]
            check((order,b,g,{"a":1} if x%3==0 else {}),
                  (other,c,h,{"b":2} if y%2==0 else {}),
                  allow,{i:(-2,3) for i in allow},{i:prices[i] for i in allow},
                  list(subs(vs))[1:],counts)
    return dict(counts)


def stress(full):
    counts=Counter()
    rng=random.Random(235190)
    for run in range(800 if full else 50):
        n=rng.randint(2,7)
        vs=list("abcdefg"[:n])
        def gen():
            order=rng.sample(vs,n)
            wa={j:{i:rng.choice([-2,-1,1,2,F(2,3)]) for i in order[:k]
                   if rng.random()<.55} for k,j in enumerate(order)}
            return order,{i:rng.randint(-1,1) for i in order},wa
        def pins():
            return {i:rng.choice([-1,0,1]) for i in vs if rng.random()<.27}
        a=(*gen(),pins())
        b=(*(a[:3] if run%2 else gen()),pins())
        ts=rng.sample(vs,rng.randint(1,min(n,3)))
        allow=[i for i in vs if rng.random()<.85]
        levels={i:(F(rng.randint(-7,0),3),F(rng.randint(1,7),2)) for i in allow}
        prices={i:F(rng.randint(0,6),rng.randint(1,5)) for i in allow}
        check(a,b,allow,levels,prices,[ts],counts)
        # Flip the models and inspect another singleton, preserving prices.
        check(b,a,allow,levels,prices,[ts,[ts[0]]],counts)
    return dict(counts)


def chain(max_width):
    counts=Counter()
    for k in range(1,max_width+1):
        vs=["x"+str(i) for i in range(k+1)]
        # A=I-(I+B)^(-1) for a unit chain B. The direct equations are
        # generated without using either World or the transfer compiler.
        g={j:{i:(-1)**(z-y-1) for y,i in enumerate(vs[:z])} for z,j in enumerate(vs)}
        h={j:{i:w for i,w in terms.items() if i!=vs[0]} for j,terms in g.items()}
        base=dict.fromkeys(vs,0)
        p,q=world(base,g),world(base,h)
        w=separate(p,q,[vs[-1]])
        if (w is None or w.cost!=k or w.trials!=2 or w.support!=set(vs[:-1])
                or minimal_supports(p,q,[vs[-1]])!=(frozenset(vs[:-1]),)):
            raise AssertionError((k,w))
        a,b=[(vs,base,t,{}) for t in (g,h)]
        if direct(a,dict(w.assignments))[vs[-1]]==direct(b,dict(w.assignments))[vs[-1]]:
            raise AssertionError("bad chain")
        counts["widths"]+=1
        if k<=7:
            check(a,b,vs,dict.fromkeys(vs,(0,1)),dict.fromkeys(vs,1),[[vs[-1]]],counts)
        for j in vs[:-1]:
            if separate(p,q,[vs[-1]],editable=[i for i in vs if i!=j]) is not None:
                raise AssertionError(("unexpected shorter support",k,j))
            counts["restricted"]+=1
    return dict(counts)


def negative_tests():
    v=world({"s":0,"t":2},{"t":{"s":-1}})
    z=world({"s":0,"t":2},{})
    failures=[
        lambda:world({"t":0},{"t":{"t":1}}),
        lambda:world({"t":0},{},{"s":1}),
        lambda:separate(v,z,[]),
        lambda:separate(v,z,["z"]),
        lambda:separate(v,z,["t"],editable=["s","s"]),
        lambda:separate(v,z,["t"],editable=[],costs={"s":1}),
        lambda:separate(v,z,["t"],costs={"s":-1}),
        lambda:separate(v,z,["t"],costs={"s":.5}),
        lambda:separate(v,z,["t"],levels={"s":(1,1)}),
        lambda:separate(v,z,["t"],levels={"s":(True,3)}),
        lambda:separate(v,world({"t":0},{}),["t"]),
    ]
    for f in failures:
        try:
            f()
        except ValueError:
            continue
        raise AssertionError("invalid input was accepted")
    return len(failures)


def result(full=False):
    return dict(full=full,negative_tests=negative_tests(),small=small(full),
                randomized=stress(full),chain=chain(40 if full else 8))


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--full",action="store_true")
    print(json.dumps(result(ap.parse_args().full),sort_keys=True,indent=2))
