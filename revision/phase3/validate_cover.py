"""Cross-check the length and order parameters against a complete path oracle."""
from collections import Counter
from itertools import combinations,product
from random import Random
from math import inf
from engine.compressed import (compressed_confirmations,verify_exact,_antichain,_conflicts,
                               _distance,_erase,_make,_single,_outside_antichain,_parameter)
from engine.marked import Catalogue,replacement
from engine.access import PartialAccess
from .validate_confirm import all_subsets


def require(test):
    if not test:
        raise AssertionError("parameter check failed")


def build(vertices,arcs):
    """Encode each positive arc length by a private-free string of shared relays."""
    b=dict.fromkeys([*vertices,"z"],0)
    parents={j:{} for j in b}
    sources={j:False for j in vertices}
    opts=[]
    for (i,j),length in arcs.items():
        old=i
        for _ in range(length):
            r="r"+str(len(opts))
            opts.append(replacement(r,r,private=False,at_base=int(old is None),
                                     parents={} if old is None else {old:1}))
            b[r]=0
            old=r
        if old is None:
            sources[j]=True
        else:
            parents[j][old]=1
    for i in vertices:
        opts.append(replacement(i,i,private=True,at_base=int(sources[i]),parents=parents[i]))
    return Catalogue(b,{"z":parents["z"]},["z"],opts)


def paths(vertices,arcs):
    for n in range(1,len(vertices)+1):
        for path in combinations(vertices,n):
            y=(None,*path,"z")
            if all((i,j) in arcs for i,j in zip(y,y[1:])):
                yield path,sum(arcs[i,j] for i,j in zip(y,y[1:]))


def masks(vertices,pairs):
    return min(len(d) for d in all_subsets(vertices) if all(i in d or j in d for i,j in pairs))


def reference(vertices,arcs,k,reverse):
    # Work on the physical quotient supplied by the test generator. Enumerate
    # paths, prefixes, suffixes and middles explicitly without DAG shortest paths.
    pre={i:inf for i in vertices}
    post=pre.copy()
    for d in all_subsets(vertices):
        seq=[v for v in vertices if v in d]
        if not seq:
            continue
        length=sum(arcs.get((i,j),inf) for i,j in zip(seq,seq[1:]))
        pre[seq[-1]]=min(pre[seq[-1]],arcs.get((None,seq[0]),inf)+length)
        post[seq[0]]=min(post[seq[0]],length+arcs.get((seq[-1],"z"),inf))
    def bad(i,j):
        w=arcs.get((i,j),inf)
        fail=(arcs.get((i,"z"),inf)>1+w+post[j] if reverse
              else arcs.get((None,j),inf)>1+pre[i]+w)
        return w+pre[i]+post[j]<k and fail
    comparable=set()
    conflict=set()
    for n in range(2,len(vertices)+1):
        for seq in combinations(vertices,n):
            hops=list(zip(seq,seq[1:]))
            if all(bad(i,j) for i,j in hops):
                edge=seq[0],seq[-1]
                comparable.add(edge)
                if pre[edge[0]]+sum(arcs[e] for e in hops)+post[edge[1]]<k:
                    conflict.add(edge)
    return comparable,conflict


def check(v,edges,k,cost,count):
    cat=build(v,edges)
    report=compressed_confirmations(cat,k,costs=cost,max_exceptions=None)
    require(verify_exact(cat,k,report,costs=cost))
    live=[set(seq) for seq,length in paths(v,edges) if length<=k]
    target=min(sum(cost[x] for x in d) for d in all_subsets(v) if all(d&u for u in live))
    require(report.cost==target and all(set(report.fields)&u for u in live))
    g=_make(cat,cost)
    mandatory=_single(g,k)
    g=_erase(g,mandatory)
    ordinary=[i for i in v if i not in mandatory]
    bound=[]
    for rev in (False,True):
        pairs,conflict=reference(ordinary,edges,k,rev)
        ans=_antichain(g,k,rev)
        h=masks(ordinary,pairs)
        require(h==len(ans) and all(set(ans)&set(pair) for pair in pairs))
        require(set(_conflicts(g,k,rev))==conflict)
        kappa=masks(ordinary,conflict)
        require(kappa<=h)
        count["strict_order"]+=h>kappa
        bound.append(kappa)
        alt=compressed_confirmations(cat,k,costs=cost,max_exceptions=None,
                                    variant="reverse" if rev else "forward")
        require(alt.cost==target)
    a=_parameter(g,k,None)
    require(len(a)==min(bound))
    if sum(not z.private for z in cat.actions)>k:
        require(len(report.exceptions)==len(a))
    count["runs"]+=1
    count["kappa_"+str(min(bound))]+=1
    count["strict_reverse"]+=bound[1]<bound[0]
    count["positive_interactions"]+=any(len(u)>1 for u in live)
    count["brute_feasible_paths"]+=len(live)
    count["confirm_sets"]+=2**len(v)
    count["verified_branches"]+=len(report.proofs)


def stars(m):
    # Two oppositely oriented stars. Add a path longer than the shared budget.
    v=["a"+str(i) for i in range(m)]+["x","y"]+["b"+str(i) for i in range(m)]
    e={(None,"y"):0,("x","z"):0,("x","y"):2}
    for j in range(m):
        a,b="a"+str(j),"b"+str(j)
        e.update({(None,a):0,(a,"x"):0,("y",b):0,(b,"z"):0})
    cat=build(v,e)
    g=_make(cat,dict.fromkeys(v,1))
    h=[len(_antichain(g,1,r)) for r in (False,True)]
    cert=compressed_confirmations(cat,1)
    require(h==[2,2] and len(cert.proofs)==4 and cert.cost==2 and set(cert.fields)=={"x","y"})
    for variant,cap in [("cover",1),("xi",8)]:
        try:
            compressed_confirmations(cat,1,max_exceptions=cap,variant=variant)
        except PartialAccess:
            pass
        else:
            raise AssertionError("uncaught search cap")
    return dict(private=len(v),shared=2,tail_count=m+1,head_count=m+1,
                antichain_complement=2,branches=4,optimal=list(cert.fields),cost=2)


def restricted(m):
    # Each long left-to-right relation can dominate the order but cannot
    # occur on a strictly short path. Middle point x has short additional routes.
    left=["l"+str(i) for i in range(m)]
    right=["t"+str(i) for i in range(m)]
    v=left+["a","x","b"]+right
    e={(None,"a"):0,("a","x"):0,("x","b"):0,("b","z"):0}
    for i,j in zip(left,right):
        e.update({(None,i):0,(i,"x"):1,("x",j):1,(j,"z"):0})
    cat=build(v,e)
    g=_make(cat,dict.fromkeys(v,1))
    cert=compressed_confirmations(cat,2)
    h=[len(_antichain(g,2,r)) for r in (False,True)]
    require(h==[m+2,m+2] and len(cert.exceptions)==3 and cert.cost==1 and cert.fields==("x",))
    return dict(private=len(v),shared=2*m,order_parameter=h[0],kappa=3,
                branches=8,optimum=1,solution=list(cert.fields))


def result(full=False):
    rand=Random(728351)
    count=Counter()
    for _ in range(500 if full else 40):
        v=list("ABCDEFGH"[:rand.randint(2,8)])
        e={}
        for i in v:
            if rand.random()<.45:
                e[None,i]=rand.choice([0,0,0,1,2])
            if rand.random()<.46:
                e[i,"z"]=rand.choice([0,0,0,1,2])
        for i,j in combinations(v,2):
            if rand.random()<.58:
                e[i,j]=rand.choice([0,0,0,0,1,1,2,3])
        costs={i:rand.randint(0,6) for i in v}
        for k in [1,2,3]:
            check(v,e,k,costs,count)
    # All labelled edge subsets for one canonical topological order.
    n=6 if full else 4
    v=list("abcdef"[:n])
    edges=list(combinations(v,2))
    lattices=0
    for bits in product((0,1),repeat=len(edges)):
        g={i:[] for i in v}
        for (i,j),active in zip(edges,bits):
            if active:
                g[i].append(j)
        c=_outside_antichain(g)
        reachable={i:set() for i in v}
        for i in reversed(v):
            for j in g[i]:
                reachable[i].add(j)
                reachable[i]|=reachable[j]
        pairs={(i,j) for i in v for j in reachable[i]}
        require(masks(v,pairs)==len(c) and all(set(c)&set(p) for p in pairs))
        lattices+=1
    return dict(dag_count=lattices,paths=dict(count),stars=stars(48),budget=restricted(40))


if __name__=="__main__":
    import sys
    print(result("--full" in sys.argv))
