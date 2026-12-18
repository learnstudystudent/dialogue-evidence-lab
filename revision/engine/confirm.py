"""Cheapest field confirmations under a Cartesian family of local alternatives.

Prices in this module are per confirmation, unrelated to action plausibilities.
The result guarantees agreement if the proposed values at the selected fields
are confirmed. A changed user answer calls for re-centring and another audit.
"""
from collections import defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction as F
from .linear import _q,_mapping,_list
from .marked import Catalogue, _encode

_SOURCE=("source",)
_SINK=("sink",)


@dataclass(frozen=True)
class Challenge:
    amount:F
    chain:tuple[str,...]


@dataclass(frozen=True)
class Confirmation:
    fields:tuple[str,...]
    cost:F
    packing:tuple[Challenge,...]

    def as_dict(self):
        return dict(fields=list(self.fields),cost=_encode(self.cost),
               packing=[dict(amount=_encode(p.amount),chain=list(p.chain)) for p in self.packing])


def _prices(cat,costs):
    if not isinstance(cat,Catalogue):
        raise ValueError("a Catalogue is required")
    sites={a.site for a in cat.actions if a.private}
    costs={} if costs is None else _mapping(costs)
    if set(costs)-sites:
        raise ValueError("unexpected confirmation cost")
    price={i:_q(costs.get(i,1)) for i in sites}
    if any(x<0 for x in price.values()):
        raise ValueError("negative confirmation cost")
    return price


def _network(cat,price):
    # All private actions at j have the same continuation options, even when
    # their (signed) incoming coefficients differ. The first step is retained
    # as an action key on the incoming arc for independently replayable paths.
    big=1+sum(price.values(),F())
    caps={}
    labels={}
    def arc(u,v,capacity=big,action=None):
        if (u,v) not in caps:
            caps[u,v]=capacity
            if action is not None:
                labels[u,v]=action
    for j in cat._order:
        for a in cat._bysite[j]:
            if a.private:
                arc((j,"gate"),(j,1),price[j])
            def arrival(flag):
                return (j,"gate") if a.private else (j,flag)
            if a.at_base!=cat._base[j]:
                arc(_SOURCE,arrival(0),action=a.key)
            for i,_ in cat._arcs[a.key]:
                for flag in (0,1):
                    arc((i,flag),arrival(flag),action=a.key)
        if cat._readout[j]:
            arc((j,1),_SINK)
    return caps,labels


def _search(adj,residual):
    prev={_SOURCE:None}
    queue=deque([_SOURCE])
    while queue and _SINK not in prev:
        u=queue.popleft()
        for v in adj[u]:
            if v not in prev and residual.get((u,v),0)>0:
                queue.append(v)
                prev[v]=u
    path=[]
    if _SINK in prev:
        at=_SINK
        while at!=_SOURCE:
            a=prev[at]
            path.append((a,at))
            at=a
    return path[::-1],prev.keys()


def _solve(caps):
    residual=dict(caps)
    adj=defaultdict(list)
    for u,v in caps:
        if (v,u) in caps:
            raise ArithmeticError("network must be a DAG")
        residual[v,u]=F()
        adj[u].append(v)
        adj[v].append(u)
    value=F()
    while True:
        path,reachable=_search(adj,residual)
        if not path:
            break
        d=min(residual[e] for e in path)
        value+=d
        for u,v in path:
            residual[u,v]-=d
            residual[v,u]+=d
    flow={e:v-residual[e] for e,v in caps.items()}
    paths=[]
    while True:
        path,_=_search(adj,flow)
        if not path:
            break
        d=min(flow[e] for e in path)
        for e in path:
            flow[e]-=d
        paths.append((d,path))
    if any(flow.values()) or sum(d for d,_ in paths)!=value:
        raise ArithmeticError("flow decomposition")
    return value,reachable,paths


def minimum_confirmations(cat,*,costs=None):
    """Return a minimum-price sufficient set and a dual packing of real tests.

    All combinations of available replacements at distinct sites are allowed.
    There is no limit on the number or weight of shared future actions.
    """
    price=_prices(cat,costs)
    caps,labels=_network(cat,price)
    value,reach,paths=_solve(caps)
    ask=tuple(sorted(j for j in price if (j,"gate") in reach and (j,1) not in reach))
    tests=[]
    for amount,path in paths:
        keys=tuple(labels[e] for e in path if e in labels)
        # A nonzero chain can cancel against a smaller chain when all actions
        # are applied. Shrink each packed chain to a true separating subset.
        trial=cat.cheapest(available=keys)
        if trial is None:
            raise ArithmeticError("packed path has no real test")
        tests.append(Challenge(amount,trial.chain))
    out=Confirmation(ask,value,tuple(tests))
    if not verify(cat,out,costs=price):
        raise ArithmeticError("dual confirmation certificate failed")
    return out


def verify(cat,answer,*,costs=None,max_shared=None):
    """Independent certificate checker. No residual network or flow solver.

    Upper bound uses a fresh two-state reachability pass. The lower bound uses
    actual pairs of equation evaluations, *not* a nonzero symbolic term alone.
    """
    price=_prices(cat,costs)
    if not isinstance(answer,Confirmation):
        return False
    try:
        asked=set(_list(answer.fields))
        if not asked<=price.keys() or sum(price[j] for j in asked)!=_q(answer.cost):
            return False
        available=[a.key for a in cat.actions if not (a.private and a.site in asked)]
        if cat.cheapest(available=available,max_shared=max_shared) is not None:
            return False
        spent=defaultdict(F)
        total=F()
        bykey={a.key:a for a in cat.actions}
        for test in answer.packing:
            if not isinstance(test,Challenge) or _q(test.amount)<=0:
                return False
            x,y=cat.compare(test.chain)
            if max_shared is not None and sum(not bykey[i].private for i in test.chain)>max_shared:
                return False
            if x==y:
                return False
            sites={bykey[i].site for i in test.chain if bykey[i].private}
            if not sites:
                return False
            for j in sites:
                spent[j]+=test.amount
                if spent[j]>price[j]:
                    return False
            total+=test.amount
        return total==answer.cost
    except (KeyError,ValueError,TypeError):
        return False
