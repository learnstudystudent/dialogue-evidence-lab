"""Exact confirmation by contraction of common-only path segments.

The exponential parameter is a subset of sites where a prefix cannot be
replaced by a single shared activation. Every branch carries a checkable
lower bound or a real test proving that branch infeasible.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from .linear import _list,_q
from .confirm import (_prices,_solve,_SOURCE,_SINK,Challenge)
from .access import _limit,_uncovered,_challenge,PartialAccess
from .marked import _encode

S,T=_SOURCE,_SINK


@dataclass(frozen=True)
class Segment:
    shared:int
    keys:tuple[str,...]

    def then(self,b):
        return Segment(self.shared+b.shared,self.keys+b.keys)

    @property
    def rank(self):
        return self.shared,len(self.keys),self.keys


def _put(row,key,segment):
    if key not in row or segment.rank<row[key].rank:
        row[key]=segment


def _segments(cat,origin):
    """Start at source, or immediately after a private action at origin."""
    entry={}
    pure={} if origin is None else {origin:Segment(0,())}
    for j in cat._order:
        for a in cat._bysite[j]:
            one=Segment(int(not a.private),(a.key,))
            ends=entry if a.private else pure
            if origin is None and a.at_base!=cat._base[j]:
                _put(ends,j,one)
            for i,_ in cat._arcs[a.key]:
                if i in pure:
                    _put(ends,j,pure[i].then(one))
        # Do not add a source-to-sink arc for a purely common path.
        if origin is not None and j in pure and cat._readout[j]:
            _put(entry,T,pure[j])
    return entry


def _make(cat,price):
    return {S:_segments(cat,None)}|{i:_segments(cat,i) for i in cat._order if i in price}


def _erase(g,delete):
    return {j:{q:a for q,a in row.items() if q not in delete}
            for j,row in g.items() if j not in delete}


def _contract(g,locked):
    """Eliminate the retained exceptions by min-plus updates in DAG order."""
    g={j:row.copy() for j,row in g.items()}
    for j in list(g):
        if j not in locked:
            continue
        outgoing=g.pop(j)
        for row in g.values():
            if j in row:
                head=row.pop(j)
                for t,tail in outgoing.items():
                    _put(row,t,head.then(tail))
    return g


def _single(g,k):
    return {i:start.then(g[i][T]) for i,start in g[S].items()
            if i!=T and T in g[i] and start.shared+g[i][T].shared<=k}


def _distance(g,k):
    # k+1 also serves as a saturated infinity. No relevant path can cost more.
    xi={j:k+1 for j in g}
    xi[S]=0
    xi[T]=k+1
    for i,row in g.items():
        for j,arc in row.items():
            xi[j]=min(xi[j],xi[i]+arc.shared)
    delta={T:0}
    for i in reversed(list(g)):
        delta[i]=min([k+1]+[edge.shared+delta[j] for j,edge in g[i].items()])
    return xi,delta


def _exceptions(g,k,variant):
    # delta permits later private sites. Replacing it by the shared-only
    # terminal distance is unsound when a retained exception becomes internal.
    xi,delta=_distance(g,k)
    bad=set()
    for i in g:
        if i==S:
            continue
        for j,arc in g[i].items():
            cost=arc.shared+(xi[i] if variant=="xi" else 0)
            if (j!=T and cost+delta[j]<k and
                    (j not in g[S] or g[S][j].shared>cost+1)):
                bad.add(i)
                break
    return tuple(sorted(bad))


def _outside_antichain(adjacency):
    """Return the complement of a maximum antichain in a topologically ordered DAG.

    A matching on the transitive closure gives the size of a minimum vertex
    cover in the split bipartite graph. Vertices with neither copy covered
    form an antichain. A matching of size m chains the original n vertices
    into n-m paths in the closure, proving equality.
    """
    reachable={}
    caps={}
    big=F(len(adjacency)+1)
    for i in reversed(adjacency):
        targets=reachable[i]=set()
        for j in adjacency[i]:
            targets.add(j)
            targets.update(reachable[j])
        if targets:
            caps[S,(i,0)]=F(1)
        for j in sorted(targets):
            caps[(i,0),(j,1)]=big
            caps[(j,1),T]=F(1)
    value,reach,_=_solve(caps)
    cover={j for j in adjacency if
           ((S,(j,0)) in caps and (j,0) not in reach) or (j,1) in reach}
    ordinary=adjacency.keys()-cover
    if value!=len(cover) or any(reachable[j]&ordinary for j in ordinary):
        raise ArithmeticError("invalid poset certificate")
    return tuple(sorted(cover))


def _violation(g,k,backward=False):
    """Return arcs whose first (or last) pure shared segment may be too long."""
    xi,delta=_distance(g,k)
    violation={i:[] for i in g if i!=S}
    for i in violation:
        for j,edge in g[i].items():
            if j==T or xi[i]+edge.shared+delta[j]>=k:
                continue
            if backward:
                bad=T not in g[i] or g[i][T].shared>1+edge.shared+delta[j]
            else:
                bad=j not in g[S] or g[S][j].shared>1+edge.shared+xi[i]
            if bad:
                violation[i].append(j)
    return violation,xi,delta


def _antichain(g,k,backward=False):
    return _outside_antichain(_violation(g,k,backward)[0])


def _conflicts(g,k,backward=False):
    """Comparable pairs on a strictly short path, measured in original lengths."""
    adj,xi,delta=_violation(g,k,backward)
    pairs=[]
    for i in adj:
        if not adj[i]:
            continue
        row={i:xi[i]}
        for v in adj:
            if v not in row or row[v]+delta[v]>=k:
                continue
            if i!=v:
                pairs.append((i,v))
            for j in adj[v]:
                row[j]=min(row.get(j,k),row[v]+g[v][j].shared)
    return tuple(pairs)


def _cover_at_most(pairs,h):
    """Standard edge branching, iterative to avoid any dependence on stack limits."""
    todo=[(pairs,())]
    while todo:
        live,chosen=todo.pop()
        if not live:
            return tuple(sorted(chosen))
        if len(chosen)>=h:
            continue
        degree={}
        for i,j in live:
            degree[i]=degree.get(i,0)+1
            degree[j]=degree.get(j,0)+1
        if len(live)>(h-len(chosen))*max(degree.values()):
            continue
        edge=max(live,key=lambda e:degree[e[0]]+degree[e[1]])
        for x in sorted(edge,key=degree.get):
            todo.append((tuple(e for e in live if x not in e),chosen+(x,)))
    return None


def _parameter(g,k,cap):
    # Interleaved iterative deepening avoids paying for the harder direction.
    # Computing the set and enumerating its assignments are additive costs.
    a=_conflicts(g,k)
    if not a:
        return ()
    b=_conflicts(g,k,True)
    for h in range((len(g)-1 if cap is None else min(cap,len(g)-1))+1):
        for pairs in [a,b]:
            answer=_cover_at_most(pairs,h)
            if answer is not None:
                return answer
    raise PartialAccess(f"both exceptional covers exceed cap {cap}")


def _branch_keys(g,k,variant):
    if variant in ("delta","xi"):
        return _exceptions(g,k,variant)
    if variant=="forward":
        return _antichain(g,k)
    if variant=="reverse":
        return _antichain(g,k,True)
    left=_antichain(g,k)
    if not left:
        return left
    right=_antichain(g,k,True)
    return min((left,right),key=len)


def _shortest_cut(g,k,price):
    # After this reduction *all* remaining feasible paths have length k.
    # Keep shortest-path arcs, then solve an ordinary vertex cut.
    xi,delta=_distance(g,k)
    if xi[T]<k:
        raise ArithmeticError("a shorter path survived the exception branch")
    caps,labels={},{}
    big=1+sum(price.values(),F())
    for i,row in g.items():
        if i!=S:
            caps[(i,0),(i,1)]=price[i]
        for j,arc in row.items():
            if xi[i]+arc.shared+delta[j]==k:
                edge=(S if i==S else (i,1), T if j==T else (j,0))
                caps[edge]=big
                labels[edge]=arc.keys
    value,reach,flow=_solve(caps)
    chosen={i for i in g if i!=S and (i,0) in reach and (i,1) not in reach}
    walks=[(amount,tuple(a for e in path for a in labels.get(e,()))) for amount,path in flow]
    if sum(price[i] for i in chosen)!=value:
        raise ArithmeticError("shortest cut mismatch")
    return chosen,walks


def _cut(g,k,price):
    # In the remaining graph any budget-feasible path has zero cost until
    # the final private-to-private hop. Terminal sites can be made absorbing.
    end={j for j,row in g.items() if j!=S and T in row and row[T].shared<=k}
    caps={}
    labels={}
    big=1+sum(price.values(),F())
    def join(a,b,seg):
        caps[a,b]=big
        labels[a,b]=seg.keys
    for i,row in g.items():
        if i==S:
            continue
        caps[(i,0),(i,1)]=price[i]
        if i in end:
            join((i,1),T,row[T])
            continue
        if i in g[S] and g[S][i].shared==0:
            join(S,(i,0),g[S][i])
        for j,arc in row.items():
            if j==T:
                continue
            if j in end:
                last=arc.shared+g[j][T].shared
                if last<k:
                    raise ArithmeticError("unexpected activation deficit")
                if last==k:
                    join((i,1),(j,0),arc)
            elif not arc.shared:
                join((i,1),(j,0),arc)
    value,reach,flow=_solve(caps)
    chosen={i for i in g if i!=S and (i,0) in reach and (i,1) not in reach}
    walks=[(amount,tuple(a for e in path for a in labels.get(e,()))) for amount,path in flow]
    if sum(price[i] for i in chosen)!=value:
        raise ArithmeticError("cut mismatch")
    return chosen,walks


@dataclass(frozen=True)
class Branch:
    deleted:tuple[str,...]
    impossible:tuple[str,...]
    tests:tuple[Challenge,...]


@dataclass(frozen=True)
class Exact:
    fields:tuple[str,...]
    cost:F
    exceptions:tuple[str,...]
    proofs:tuple[Branch,...]

    def as_dict(self):
        return dict(fields=list(self.fields),cost=_encode(self.cost),
            exceptions=list(self.exceptions),proofs=[
            dict(deleted=list(b.deleted),impossible=list(b.impossible),
                tests=[dict(chain=list(w.chain),amount=_encode(w.amount)) for w in b.tests])
            for b in self.proofs])


def _choices(bad):
    for size in range(len(bad)+1):
        yield from combinations(bad,size)


def compressed_confirmations(cat,k,*,costs=None,max_exceptions=8,variant="cover"):
    """Exact in 2^h times a polynomial. Set max_exceptions=None to lift the cap.

    For all-private-site shared activation h=0, including catalogues with
    arbitrarily many shared-only sites that have zero starting residual.
    The default chooses the smaller of two covers of short-path conflicts.
    Use "antichain" for the unrestricted comparability graph, "forward" or
    "reverse" for one direction only, "xi" or "delta" for older variants.
    A cap refusal can be handled with access.bounded_confirmations().
    """
    _limit(k)
    if variant not in ("delta","xi","forward","reverse","antichain","cover"):
        raise ValueError("unknown contraction rule")
    if max_exceptions is not None:
        _limit(max_exceptions)
    price=_prices(cat,costs)
    if variant=="cover" and k>=len({a.site for a in cat.actions if not a.private}):
        from .confirm import minimum_confirmations
        solved=minimum_confirmations(cat,costs=price)
        result=Exact(solved.fields,solved.cost,(),(Branch((),(),solved.packing),))
        if not verify_exact(cat,k,result,costs=price):
            raise ArithmeticError("unrestricted certificate failed replay")
        return result
    g=_make(cat,price)
    mandatory=_single(g,k)
    g=_erase(g,mandatory)
    bad=(_parameter(g,k,max_exceptions) if variant=="cover" else _branch_keys(g,k,variant))
    if max_exceptions is not None and len(bad)>max_exceptions:
        raise PartialAccess(f"{len(bad)} exceptional predecessors exceed cap {max_exceptions}")
    base_tests=tuple(_challenge(cat,price[j],mandatory[j].keys,k) for j in sorted(mandatory) if price[j])
    proofs=[]
    best=None
    for remove in _choices(bad):
        if best is not None and sum(price[j] for j in remove)>=best[0]:
            proofs.append(Branch(remove,(),()))
            continue
        rest=_contract(_erase(g,remove),set(bad)-set(remove))
        if T in rest[S] and rest[S][T].shared<=k:
            witness=_challenge(cat,F(1),rest[S][T].keys,k)
            proofs.append(Branch(remove,witness.chain,()))
            continue
        rest[S].pop(T,None)
        extra=_single(rest,k)
        reduced=_erase(rest,extra)
        cut,walks=(_cut if variant=="delta" else _shortest_cut)(reduced,k,price)
        trials=list(base_tests)
        trials.extend(_challenge(cat,price[i],extra[i].keys,k) for i in sorted(extra) if price[i])
        trials.extend(_challenge(cat,amount,keys,k) for amount,keys in walks)
        proofs.append(Branch(remove,(),tuple(trials)))
        chosen=set(mandatory)|set(remove)|set(extra)|cut
        rank=(sum((price[i] for i in chosen),F()),len(chosen),tuple(sorted(chosen)))
        if best is None or rank<best:
            best=rank
    if best is None:
        raise ArithmeticError("no branch survived deleting all unresolved sites")
    ans=Exact(best[2],best[0],bad,tuple(proofs))
    if not verify_exact(cat,k,ans,costs=price):
        raise ArithmeticError("compressed certificate failed independent replay")
    return ans


def verify_exact(cat,k,answer,*,costs=None):
    """No contraction, shortest segment, or max-flow code is used for lower bounds.

    All branches are accounted for. On each live branch a packed true test
    charges only its *deletable* private sites. An impossible branch is
    contradicted by a test using solely retained private sites.
    """
    _limit(k)
    if not isinstance(answer,Exact):
        return False
    try:
        price=_prices(cat,costs)
        selected=set(_list(answer.fields))
        bad=set(_list(answer.exceptions))
        if (not selected<=price.keys() or not bad<=price.keys()
                or len(answer.proofs)!=(1<<len(bad)) or
                sum(price[j] for j in selected)!=_q(answer.cost) or _uncovered(cat,k,selected) is not None):
            return False
        seen=set()
        def sites(keys):
            left,right=cat.compare(keys)
            marked={cat._table[i].site for i in keys if cat._table[i].private}
            if left==right or not marked or len(keys)-len(marked)>k:
                raise ValueError("invalid separating test")
            return marked
        for b in answer.proofs:
            if not isinstance(b,Branch):
                return False
            deleted=frozenset(_list(b.deleted))
            if deleted in seen or not deleted<=bad:
                return False
            seen.add(deleted)
            if b.impossible:
                if b.tests or not sites(b.impossible)<=bad-deleted:
                    return False
                continue
            bound=sum((price[i] for i in deleted),F())
            charged={}
            for w in b.tests:
                if not isinstance(w,Challenge) or _q(w.amount)<=0:
                    return False
                private=sites(w.chain)
                if private&deleted:
                    return False
                bound+=w.amount
                for j in private-bad:
                    charged[j]=charged.get(j,F())+w.amount
                    if charged[j]>price[j]:
                        return False
            if bound<answer.cost:
                return False
        return len(seen)==(1<<len(bad))
    except (TypeError,ValueError,KeyError):
        return False
