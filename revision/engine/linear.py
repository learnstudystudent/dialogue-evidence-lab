"""Exact multi-parent revision for already-grounded, additive dialogue state.

API accepts integer/Fraction baselines and exact linear coefficients on *changes*.
No model, prompts, file access or external action is implicit in this module.
"""
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from fractions import Fraction
from json import dumps, loads
from graphlib import TopologicalSorter, CycleError

Q = Fraction


def _q(x):
    if type(x) not in (int, Q):
        raise ValueError("use int or Fraction, no floats or booleans")
    return Q(x)


def _name(x):
    if type(x) is not str or not x.strip():
        raise ValueError("expected a nonempty field name")
    return x


def _mapping(m):
    if not isinstance(m, Mapping):
        raise ValueError("expected a mapping")
    return m


def _list(seq):
    if not isinstance(seq, Iterable) or isinstance(seq, (str, bytes, Mapping)):
        raise ValueError("expected a collection of names")
    items = tuple(_name(s) for s in seq)
    if len(set(items)) != len(items):
        raise ValueError("duplicate name")
    return items


def _order(names, edges):
    try:
        return tuple(TopologicalSorter({j:sorted(edges.get(j, {})) for j in sorted(names)}).static_order())
    except CycleError as exc:
        raise ValueError("dependency cycle") from exc


def _validate(base, weights, targets, budget):
    vals = {_name(f):_q(v) for f,v in _mapping(base).items()}
    tgt = tuple(sorted(_list(targets)))
    if not tgt or set(tgt)-vals.keys() or type(budget) is not int or budget < 1:
        raise ValueError("expected known nonempty targets and positive budget")
    edges = {}
    for child, ps in _mapping(weights).items():
        if _name(child) not in vals:
            raise ValueError("unknown dependent")
        terms = {}
        for p,c in _mapping(ps).items():
            if _name(p) not in vals:
                raise ValueError("unknown parent")
            if _q(c):
                terms[p] = _q(c)
        if terms:
            edges[child] = terms
    return vals,edges,tgt


def _pack(vals, total, targets, k):
    # total[child][source] = (H-I)[source,child]. No diagonal stored.
    visible, front = set(), set(targets)
    for _ in range(k):
        if not front:
            break
        visible.update(front)
        front = {i for j in front for i in total.get(j, {})} - visible
    cols = {j:total[j] for j in visible if total.get(j)}
    order = _order(vals, cols)
    return LinearPlan(tuple(sorted(vals.items())), targets, k,
                      tuple((j,tuple(sorted(cols[j].items()))) for j in order if j in cols))


def compile_linear(base, parents, targets, k):
    """parents[j][i] is the direct coefficient of source i in output j."""
    vals, edges, tgt = _validate(base, parents, targets, k)
    total = {}
    for j in _order(vals, edges):
        col = {}
        for p, weight in edges.get(j, {}).items():
            col[p] = col.get(p, 0) + weight
            for i, v in total[p].items():
                col[i] = col.get(i, 0) + weight*v
        total[j] = {i:v for i,v in col.items() if v}
    return _pack(vals, total, tgt, k)


@dataclass(frozen=True)
class LinearPlan:
    """Immutable. Construct via compile_linear or from_json, not from raw tuples."""
    baseline: tuple
    targets: tuple
    budget: int
    columns: tuple

    def apply(self, assignments):
        # Solve z H[U,U] = u by forward substitution on the pruned H.
        # A missing column is treated as zero off the diagonal. The truncated
        # system has the same output for every allowed assignment set.
        base = dict(self.baseline)
        pins = {_name(j):_q(x) for j,x in _mapping(assignments).items()}
        if set(pins)-base.keys() or len(pins)>self.budget:
            raise ValueError("unknown field or assignment budget exceeded")
        residual = {j:v-base[j] for j,v in pins.items()}
        result = {j:pins.get(j, base[j]) for j in self.targets}
        for j, col in self.columns:
            if j not in pins and j not in result:
                continue
            effect = sum((residual[i]*v for i,v in col if i in residual),Q())
            if j in pins:
                residual[j] -= effect
            else:
                result[j] += effect
        return result

    def state(self):
        return State(self)

    def to_json(self):
        data = dict(v=1, k=self.budget, targets=self.targets,
                    base={x:str(q) for x,q in self.baseline},
                    columns={j:{i:str(v) for i,v in terms} for j,terms in self.columns})
        return dumps(data,ensure_ascii=False,sort_keys=True,separators=(",",":"))

    @classmethod
    def from_json(cls, text):
        def unique(pairs):
            d = dict(pairs)
            if len(d) != len(pairs):
                raise ValueError("duplicate keys")
            return d
        def parse(m):
            if not all(type(x) is str and len(x)<=16384 for x in _mapping(m).values()):
                raise ValueError("invalid rational")
            try:
                return {i:Q(x) for i,x in m.items()}
            except ZeroDivisionError as exc:
                raise ValueError("invalid denominator") from exc
        if not isinstance(text,str):
            raise ValueError("expected JSON text")
        d = loads(text,object_pairs_hook=unique)
        if (type(d) is not dict or set(d)!={"v","k","base","columns","targets"}
                or type(d["v"]) is not int or d["v"]!=1):
            raise ValueError("invalid snapshot version/schema")
        cols = {j:parse(ws) for j,ws in _mapping(d["columns"]).items()}
        base,cols,t = _validate(parse(d["base"]),cols,d["targets"],d["k"])
        _order(base,cols)
        plan = _pack(base,cols,t,d["k"])
        if loads(plan.to_json())!=d:
            raise ValueError("noncanonical snapshot")
        return plan


@dataclass(frozen=True)
class State:
    """Persistent pins. Explicit release restores the original equation."""
    plan: LinearPlan
    pins: tuple = ()

    def revise(self, assignments, release=()):
        pins = dict(self.pins)
        releases = set(_list(release))
        if releases-set(pins) or releases.intersection(_mapping(assignments)):
            raise ValueError("release must refer to an active pin with no new assignment")
        for j in releases:
            del pins[j]
        pins.update({_name(j):_q(x) for j,x in assignments.items()})
        self.plan.apply(pins)
        return State(self.plan,tuple(sorted(pins.items())))

    def read(self):
        return self.plan.apply(dict(self.pins))


def conditional_response(x, y, new_x, mode):
    """Bridge for one classified relation. Refuse invalid labels, ask only if ambiguous."""
    if mode not in ("D","F","?"):
        raise ValueError("invalid relation label")
    outcomes = set()
    for m in (["D","F"] if mode=="?" else [mode]):
        plan = compile_linear({"X":x,"Y":y}, {"Y":{"X":int(m=="D")}}, ["Y"], 1)
        outcomes.add(plan.apply({"X":new_x})["Y"])
    return "?" if len(outcomes)>1 else outcomes.pop()
