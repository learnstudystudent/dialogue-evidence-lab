"""Exact minimax regret by branching on indispensable isolated positions."""
from dataclasses import dataclass
from pathlib import Path
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"robust"))
from endpoints import Endpoints, isolated, _add_moves
from packing import validated, objective, _pack


@dataclass(frozen=True)
class Result:
    selected: np.ndarray
    optimum: int
    midpoint: np.ndarray
    initial: int
    maximin: np.ndarray
    maximin_regret: int
    nodes: int
    evaluated: int
    closed: bool
    lower: int


def minimize(law,cost,k=10,cap=None,max_nodes=None):
    """Globally minimize the worst attainable opportunity loss for any given endpoints.

    If max_nodes is supplied, inspect 'closed' before claiming exact optimality.
    The midpoint is always a two-approximation. No ground truth is involved.
    """
    if not isinstance(law,Endpoints):
        raise TypeError("construct Endpoints first")
    if max_nodes is not None and (type(max_nodes) is not int or max_nodes<1):
        raise ValueError("max_nodes is None or a positive integer")
    w,c,k,b = validated(law.base,cost,k,cap)
    if (k+4)*(law.total+1)>2**61:
        raise OverflowError("scale masses down")
    midtable = _add_moves(2*w,law.delta)
    assert np.all(midtable>=0)
    center,midvalue = _pack(midtable,c,k,b)
    start = law.regret(center,cost,k,cap)
    initial = upper = start.regret
    lower = (initial+1)//2
    picked = center
    # A second feasible point. For every x, regret >= max_x L(x) - L(x).
    root,ceiling = _pack(w,c,k,b)
    origin = start if np.array_equal(center,root) else law.regret(root,cost,k,cap)
    if origin.regret<upper:
        picked,upper = root,origin.regret
    n = law.n
    stack = [frozenset()]
    seen = set()
    nodes = 0
    examined = 1+int(not np.array_equal(center,root))
    # Force a subset of interior positions to be isolated. Each contributes
    # a bonus larger than the entire available mass. Feasibility is checked below.
    force_value = law.total+1
    while stack and upper>lower and (max_nodes is None or nodes<max_nodes):
        forced = stack.pop()
        if forced in seen:
            continue
        seen.add(forced)
        nodes += 1
        if not forced:
            x,cert = root,origin
        else:
            if len(forced)>k or sum(int(c[j]) for j in forced)>b or any(j+1 in forced for j in forced):
                continue
            add = np.zeros(n,dtype=np.int64)
            add[list(forced)] = force_value
            x,value = _pack(_add_moves(w,add),c,k,b)
            if value<force_value*len(forced):
                continue
            assert all(isolated(x)[list(forced)])
            base = value-force_value*len(forced)
            assert base==objective(w,x)
            if ceiling-base>=upper:
                continue
            cert = law.regret(x,cost,k,cap)
            examined += 1
            if cert.regret<upper:
                picked,upper = x,cert.regret
        assert upper>=lower
        if upper==lower or len(forced)==k:
            continue
        # An improving answer must gain > cert.regret - upper of the *new*
        # isolated positions. Discard infeasible positions and a cheap tail.
        diff = isolated(cert.rival) & ~isolated(x) & (law.delta>0)
        left = sorted((int(j) for j in np.flatnonzero(diff)
                       if j-1 not in forced and j+1 not in forced),
                      key=lambda j:(int(law.delta[j]),j))
        discarded = 0
        slack = cert.regret-upper
        for j in left:
            inc = int(law.delta[j])
            if discarded+inc<=slack:
                discarded += inc
            elif (forced|{j}) not in seen:
                stack.append(forced|{j})
    closed = not stack or upper==lower
    assert lower<=upper<=initial
    assert 2*upper>=initial+(midvalue-objective(midtable,picked))
    return Result(picked,int(upper),center,initial,root,origin.regret,nodes,examined,closed,
                  int(upper if closed else lower))
