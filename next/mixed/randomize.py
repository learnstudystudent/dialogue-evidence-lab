"""Exact private randomization under endpoint ambiguity, with primal/dual bounds.

The row player maximizes regret, the column player protects a selection.
All numbers on the public API are integers or fractions. No dataset required.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as F
from functools import reduce
from math import gcd, lcm
from pathlib import Path
import sys
import numpy as np
from numba import njit

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "robust"))
from endpoints import Endpoints, isolated, _add_moves
from packing import validated, _pack, objective


def game(matrix):
    """Restricted game by Bland simplex. Positive payoff shift avoids phase I."""
    a = [[int(v) for v in row] for row in matrix]
    m, n = len(a), len(a[0])
    assert n and all(len(row) == n for row in a)
    shift = 1 - min(map(min, a))
    # max sum(x), (A + shift) x <= 1, x >= 0
    tableau = [[F(v + shift) for v in row] + [F(i == j) for j in range(m)] + [F(1)]
               for i,row in enumerate(a)]
    tableau.append([F(-1)] * n + [F(0)] * (m + 1))
    basis = list(range(n, n+m))
    while True:
        j = next((j for j,v in enumerate(tableau[-1][:-1]) if v < 0), None)
        if j is None:
            break
        _,_,i = min((row[-1]/row[j],basis[i],i)
                    for i,row in enumerate(tableau[:-1]) if row[j] > 0)
        pivot = tableau[i][j]
        basis[i] = j
        normal = [v/pivot for v in tableau[i]]
        for r,row in enumerate(tableau):
            if r != i and row[j]:
                tableau[r] = [v - row[j]*u for u,v in zip(normal,row)]
        tableau[i] = normal
    total = tableau[-1][-1]
    col = [F(0)]*n
    for i,j in enumerate(basis):
        if j < n:
            col[j] = tableau[i][-1] / total
    row = [v / total for v in tableau[-1][n:n+m]]
    value = 1 / total - shift
    assert sum(col) == sum(row) == 1 and min(col+row) >= 0
    assert max(sum(v*p for v,p in zip(line,col)) for line in a) == value
    assert min(sum(v*p for v,p in zip(line,row)) for line in zip(*a)) == value
    return col,row,value


@njit
def _close_actions(w,cost,k,B):
    """Keep all suffix decisions within k units of the integral optimum."""
    n = len(cost)
    keep = np.empty((n,k+1,3,B+1),dtype=np.uint8)
    future = np.zeros((k+1,3,B+1),dtype=np.int64)
    now = np.empty_like(future)
    for i in range(n-1,-1,-1):
        c = cost[i]
        bonus = 0
        for tail in range(3):
            bonus += w[i,tail]
            for left in range(k+1):
                for budget in range(B+1):
                    skip = future[left,0,budget]
                    take = -2**62
                    if left and c<=budget:
                        take = bonus + future[left-1,min(tail+1,2),budget-c]
                    best = max(take,skip)
                    keep[i,left,tail,budget] = (1 if skip+k>=best else 0) + (2 if take+k>=best else 0)
                    now[left,tail,budget] = best
        future,now = now,future
    return keep


def _big(law, c, k, B, numer, denom, scale):
    """Exact DP using arbitrary integers only near ties. See README for proof."""
    approx = np.asarray([v*scale//denom for v in numer],dtype=np.int64)
    keep = _close_actions(_add_moves(scale*law.base,approx),c,k,B)
    u = numer+[0,0]
    gain = []
    for i,r in enumerate(law.base.tolist()):
        one = r[0]*denom + u[i]
        two = one + r[1]*denom - u[i] - u[i-1]
        three = two + r[2]*denom + u[i-1]
        gain.append((one,two,three))
    initial = (0,k,0,B)
    stack, memo = [initial],{}
    cost = c.tolist()
    # An explicit stack avoids Python recursion depth limits.
    while stack:
        state = stack[-1]
        i,left,tail,budget = state
        if state in memo:
            stack.pop()
            continue
        if i == len(c):
            memo[state] = (0,None)
            stack.pop()
            continue
        code = keep[state]
        s = (i+1,left,0,budget)
        t = (i+1,left-1,min(tail+1,2),budget-cost[i])
        if code & 1 and s not in memo:
            stack.append(s)
        elif code & 2 and t not in memo:
            stack.append(t)
        else:
            if code==2 or (code==3 and memo[t][0]+gain[i][tail] > memo[s][0]):
                memo[state] = (memo[t][0]+gain[i][tail], t)
            else:
                memo[state] = (memo[s][0], s)
            stack.pop()
    x = np.zeros(law.n,dtype=bool)
    state = initial
    for i in range(law.n):
        state = memo[state][1]
        x[i] = state[2]>0
    return x, memo[initial][0]


def optimize(law,c,k,B,numer,denom):
    """Maximize b(X) + sum_{i isolated in X} numer_i / denom."""
    assert len(numer)==law.n and denom>0
    assert all(0<=v<=int(d)*denom for d,v in zip(law.delta,numer))
    common = reduce(gcd,numer,denom)
    denom //= common
    numer = [int(x)//common for x in numer]
    scale = (2**59) // max(1,law.total)
    if denom <= scale:
        w = _add_moves(law.base * denom, np.asarray(numer, dtype=np.int64))
        x,value = _pack(w,c,k,B)
    else:
        x,value = _big(law,c,k,B,numer,denom,scale)
    true = denom*objective(law.base,x) + sum(numer[i] for i in np.flatnonzero(isolated(x)))
    assert int(value) == true and x.sum() <= k and c[x].sum() <= B
    return x,F(true,denom)


def mixture(dist):
    """Return integer weights and their sum."""
    assert dist and sum(p for p,_ in dist)==1 and all(p>0 for p,_ in dist)
    d = lcm(*(p.denominator for p,_ in dist))
    a = [int(p*d) for p,_ in dist]
    assert sum(a)==d
    return a,d


def _response(law,c,k,B,dist,rival):
    mass,d = mixture(dist)
    counts = [0] * law.n
    base = 0
    delta = law.delta.tolist()
    for a,(_,x) in zip(mass,dist):
        base += a*objective(law.base,x)
        for i in np.flatnonzero(isolated(x)):
            counts[i] += a
    if rival:
        y,v = optimize(law,c,k,B,[di*(d-i) for di,i in zip(delta,counts)],d)
        upper = v-F(base,d)
        w = law.witness(y)
        assert sum(p*(objective(w,y)-objective(w,x)) for p,x in dist) == upper
        return y,upper
    bonus = [di*i for di,i in zip(delta,counts)]
    x,v = optimize(law,c,k,B,bonus,d)
    lower = F(base+sum(bonus),d)-v
    assert sum(p*law.bounds(y,x)[1] for p,y in dist)==lower
    return x,lower


@dataclass(frozen=True)
class Mixed:
    selection: list
    opponent: list
    upper: F
    lower: F
    rival: np.ndarray
    response: np.ndarray
    rounds: int
    midpoint_regret: int

    @property
    def closed(self):
        return self.upper == self.lower


def _dist(masks,probs):
    return [(p,x) for p,x in zip(probs,masks) if p]


def solve_mixed(law,cost,k=10,cap=None,max_rounds=100):
    """Return two distributions, a genuine upper/lower certificate and witnesses."""
    if not __debug__:
        raise RuntimeError("run without -O")
    if max_rounds is not None and (type(max_rounds) is not int or max_rounds<1):
        raise ValueError("max_rounds must be positive or None")
    w,c,k,B = validated(law.base,cost,k,cap)
    m,_ = _pack(_add_moves(2*w,law.delta),c,k,B)
    cert = law.regret(m,cost,k,cap)
    cols = [m]
    rows = [cert.rival] if cert.regret else [m]
    if not cert.regret:
        pure = [(F(1),m)]
        return Mixed(pure,pure,F(0),F(0),m,m,0,0)
    seen_c = {m.tobytes()}
    seen_r = {rows[0].tobytes()}
    losses = {}
    def key(y,x):
        t = (y.tobytes(),x.tobytes())
        if t not in losses:
            losses[t] = law.bounds(y,x)[1]
        return losses[t]
    it = 0
    while True:
        it += 1
        a,b,v = game([[key(y,x) for x in cols] for y in rows])
        defender,attacker = _dist(cols,a), _dist(rows,b)
        y,hi = _response(law,c,k,B,defender,True)
        x,lo = _response(law,c,k,B,attacker,False)
        assert lo<=v<=hi and 2*hi>=cert.regret
        if lo==hi or it==max_rounds:
            return Mixed(defender,attacker,hi,max(lo,F(cert.regret,2)),y,x,it,cert.regret)
        if hi>v:
            assert y.tobytes() not in seen_r
            seen_r.add(y.tobytes())
            rows.append(y)
        if lo<v:
            assert x.tobytes() not in seen_c
            seen_c.add(x.tobytes())
            cols.append(x)
