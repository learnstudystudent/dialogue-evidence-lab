"""Budgeted selection of complete short intervals on ordered document spans.

No learning or reference labels. Positions are integer offsets in a document.
The exact solver maximizes an explicit objective, not answer correctness.
"""
from collections import Counter,defaultdict


def solve(rows,weights,forced,budget,priority):
    """Return (chosen items in priority order, integer objective).

    rows contains (document, position). Weights map (doc,left,right) to an
    integer and use inclusive intervals of one to three consecutive positions.
    The lexicographic tie-break prefers including the first differing item in
    priority. Each selected span costs one unit. Exactly budget are selected.
    """
    ordered=sorted(rows)
    available=set(ordered)
    priority=tuple(priority)
    forced=set(forced)
    if (len(available)!=len(ordered) or len(priority)!=len(ordered)
            or available!=set(priority) or not forced<=available or
            type(budget) is not int or not len(forced)<=budget<=len(ordered)):
        raise ValueError("invalid candidates, depth, priority or protected spans")
    credit=defaultdict(lambda:[0,0,0,0])
    for (doc,a,b),value in weights.items():
        if (type(value) is not int or value<0 or not 1<=b-a+1<=3 or
                any((doc,i) not in available for i in range(a,b+1))):
            raise ValueError("invalid interval, support or weight")
        credit[doc,b][b-a+1]+=value
    bit={x:1<<i for i,x in enumerate(reversed(priority))}
    dp={(0,0):(0,0)}
    prev=None
    for node in ordered:
        doc,p=node
        continuous=prev==(doc,p-1)
        prev=node
        _,u,v,w=credit[node]
        gain=(0,u,u+v,u+v+w)
        nxt={}
        lock=node in forced
        m=bit[node]
        for (used,tail),old in dp.items():
            if not lock:
                key=(used,0)
                if key not in nxt or old>nxt[key]:
                    nxt[key]=old
            if used<budget:
                length=1+tail if continuous else 1
                trial=(old[0]+gain[length],old[1]|m)
                key=(used+1,min(2,length))
                if key not in nxt or trial>nxt[key]:
                    nxt[key]=trial
        dp=nxt
    score,mask=max(val for (q,_),val in dp.items() if q==budget)
    chosen=[x for x in priority if mask&bit[x]]
    return chosen,score


def value(chosen,weights):
    s=set(chosen)
    return sum(v for (d,a,b),v in weights.items() if all((d,x) in s for x in range(a,b+1)))


def proposals(anchors,sizes):
    """Define one-, two- and three-span hypotheses around ranked anchors."""
    anchors=list(anchors)
    if len(set(anchors))!=len(anchors):
        raise ValueError("duplicate anchors")
    weights=Counter()
    rows=set(anchors)
    for r,(doc,t) in enumerate(anchors,1):
        n=sizes[doc]
        if not 0<=t<n:
            raise ValueError("anchor outside document")
        for length,factor in ((1,3),(2,2),(3,1)):
            starts=range(max(0,t-length+1),min(t,n-length)+1)
            if not starts:
                continue
            bonus=(1000000//r)*factor*(6//len(starts))
            for a in starts:
                weights[doc,a,a+length-1]+=bonus
                rows.update((doc,j) for j in range(a,a+length))
    priority=anchors+sorted(rows.difference(anchors))
    return rows,weights,priority


def greedy(priority,weights,forced,budget):
    """Maximize the marginal reward of one extra item. Ties use priority."""
    chosen=list(forced)
    seen=set(chosen)
    edges=defaultdict(list)
    for (d,a,b),w in weights.items():
        row=frozenset((d,i) for i in range(a,b+1))
        for u in row:
            edges[u].append((row-{u},w))
    while len(chosen)<budget:
        eligible=(x for x in priority if x not in seen)
        best=max(eligible,key=lambda x:sum(w for needs,w in edges[x] if needs<=seen))
        seen.add(best)
        chosen.append(best)
    return chosen


def neighbors(anchors,sizes,k=10,protect=0):
    chosen=list(anchors[:protect])
    for d,p in anchors:
        for j in (p,p-1,p+1):
            x=(d,j)
            if 0<=j<sizes[d] and x not in chosen:
                chosen.append(x)
                if len(chosen)==k:
                    return chosen
    if len(chosen)!=k:
        raise ValueError("insufficient anchors")
    return chosen


def select(anchors,sizes):
    """Return B, W, P, J and D for the fixed protocol, with their controls."""
    anchors=list(anchors)
    if len(anchors)!=20:
        raise ValueError("need twenty unique anchors")
    forced=anchors[:3]
    rows,weights,priority=proposals(anchors,sizes)
    optimum,score=solve(rows,weights,forced,10,priority)
    choices=dict(B=anchors[:10],W=neighbors(anchors,sizes),
                 P=neighbors(anchors,sizes,protect=3),
                 J=greedy(priority,weights,forced,10),D=optimum)
    scores={name:value(output,weights) for name,output in choices.items()}
    for name,output in choices.items():
        assert len(output)==len(set(output))==10 and set(output)<=rows
        if name!="W":
            assert set(forced)<=set(output) and scores[name]<=score
    assert scores["D"]==score
    return choices,scores
