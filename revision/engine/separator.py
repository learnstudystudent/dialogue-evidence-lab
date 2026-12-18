"""Minimal distinguishing future edits for two exact affine dialogue states.

All effects are computed locally. There is no model or external action here.
Public entry points are world(), separate() and minimal_supports().
"""
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction as F
from graphlib import TopologicalSorter
from .linear import LinearPlan, compile_linear, _list, _mapping, _q


@dataclass(frozen=True)
class World:
    """Use world() to remove incoming edges of all currently pinned fields."""
    plan: LinearPlan

    def evaluate(self, assignments, targets):
        vals = self.plan.apply(assignments)
        return {t: vals[t] for t in targets}


def world(values, parents, pins=None):
    """Build from ORIGINAL baselines and direct weights, before persistent pins."""
    names = tuple(_mapping(values))
    plan = compile_linear(values, parents, names, len(names))
    if pins is None:
        return World(plan)
    pins = dict(_mapping(pins))
    active = plan.apply(pins)
    residual = {j: col for j,col in parents.items() if j not in pins}
    return World(compile_linear(active, residual, names, len(names)))


@dataclass(frozen=True)
class Witness:
    cost: F
    kind: str
    path: tuple[str, ...]   # includes terminal, and the differing edge if present
    assignments: tuple[tuple[str,F], ...]
    left: tuple[tuple[str,F], ...]
    right: tuple[tuple[str,F], ...]
    trials: int

    @property
    def support(self):
        return frozenset(k for k,_ in self.assignments)

    def as_dict(self):
        def encode(q):
            return int(q) if q.denominator==1 else str(q)
        def mapping(items):
            return {k:encode(v) for k,v in items}
        return dict(cost=encode(self.cost), kind=self.kind, path=list(self.path),
                    assignments=mapping(self.assignments), left=mapping(self.left),
                    right=mapping(self.right), trials=self.trials)


def _instance(left, right, targets, editable):
    if not isinstance(left,World) or not isinstance(right,World):
        raise ValueError("use world() for both states")
    b, c = dict(left.plan.baseline),dict(right.plan.baseline)
    ts = tuple(sorted(_list(targets)))
    allow = set(b) if editable is None else set(_list(editable))
    if b.keys()!=c.keys() or not ts or (set(ts)|allow) - b.keys():
        raise ValueError("states and field names must match, with at least one target")
    B = {j:dict(ps) for j,ps in left.plan.columns}
    C = {j:dict(ps) for j,ps in right.plan.columns}
    common, diff = {}, {}
    for j in b:
        p, q = B.get(j,{}), C.get(j,{})
        common[j] = tuple(i for i,v in p.items() if v==q.get(i) and i in allow)
        # Keep a stable iteration order. Strict zero entries are absent.
        diff[j] = tuple(i for i in dict.fromkeys((*p,*q))
                        if i in allow and p.get(i)!=q.get(i))
    order = tuple(TopologicalSorter(common).static_order())
    return b,c,ts,allow,common,diff,order[::-1]


def separate(left, right, targets, *, editable=None, costs=None, levels=None):
    """Return a minimum-price separating assignment, or None if impossible.

    Prices are nonnegative exact numbers (default 1), evaluated once per field.
    Uneditable fields cannot be assigned, but may still be observed as targets.
    Each editable field may use either of two distinct absolute values, default
    0 and 1. A certificate never requires more than these two values. Ties prefer
    fewer fields, then an edge witness, then deterministic field names.
    """
    b,c,ts,allow,common,diff,order = _instance(left,right,targets,editable)
    costs = {} if costs is None else _mapping(costs)
    levels = {} if levels is None else _mapping(levels)
    if (costs.keys() | levels.keys()) - allow:
        raise ValueError("unexpected cost or pair for an uneditable field")
    price = {i:_q(costs.get(i,1)) for i in allow}
    if any(w<0 for w in price.values()):
        raise ValueError("negative price")
    values = {}
    for i in allow:
        pair = levels.get(i,(0,1))
        if type(pair) not in (list,tuple) or len(pair)!=2 or _q(pair[0])==_q(pair[1]):
            raise ValueError("each field needs two distinct exact absolute values")
        values[i] = tuple(map(_q,pair))

    # Topological shortest paths to targets through equal nonzero total effects.
    # (cost, count) is strictly increasing even if a field is free to overwrite.
    dist, nxt = {t:(F(),0) for t in ts}, {}
    best = None
    for j in order:
        if j not in dist:
            continue
        d,h = dist[j]
        if b[j]!=c[j]:
            candidate = d,h,1,j,j
            if best is None or candidate<best:
                best = candidate
        for i in diff[j]:
            candidate = d+price[i],h+1,0,i,j
            if best is None or candidate<best:
                best = candidate
        for i in common[j]:
            via = d+price[i],h+1
            if i not in dist or via<dist[i] or (via==dist[i] and j<nxt[i]):
                dist[i],nxt[i] = via,j
    if best is None:
        return None

    cost,size,baseline,i,j = best
    path = [j] if baseline else [i,j]
    while path[-1] in nxt:
        path.append(nxt[path[-1]])
    if len(set(path))!=len(path) or len(path)!=size+1:
        raise ArithmeticError("inconsistent separating path")
    pins = {v:values[v][0] for v in path[:-1]}
    # All proper subsets agree. If equally cheap certificates exist on this
    # support, an edge witness takes priority. Its slope at i is nonzero.
    for attempt in range(1,2 if baseline else 3):
        if attempt==2:
            pins[i] = values[i][1]
        x,y = left.evaluate(pins,ts),right.evaluate(pins,ts)
        if x[path[-1]]!=y[path[-1]]:
            return Witness(cost,"baseline" if baseline else "edge",tuple(path),
                           tuple(sorted(pins.items())),tuple(x.items()),tuple(y.items()),attempt)
    raise ArithmeticError("certificate did not discriminate on the promised target")


def _insert(sets, candidate):
    if any(old<=candidate for old in sets):
        return
    sets[:] = [old for old in sets if not candidate<old]
    sets.append(candidate)


def minimal_supports(left, right, targets, *, editable=None):
    """List ALL inclusion-minimal distinguishing sets. May be exponential.

    A superset can mask the discrepancy. This function answers a different
    question from whether the exact set of fields supplied can discriminate.
    """
    b,c,ts,_,common,diff,order = _instance(left,right,targets,editable)
    stacks = {v:[frozenset()] if v in ts else [] for v in b}
    found = []
    for j in order:
        for tail in stacks[j]:
            if any(m<=tail for m in found):
                continue
            if b[j]!=c[j]:
                _insert(found,tail)
                continue
            for i in diff[j]:
                _insert(found,tail|{i})
            for i in common[j]:
                _insert(stacks[i],tail|{i})
    return tuple(sorted(found,key=lambda s:(len(s),sorted(s))))
