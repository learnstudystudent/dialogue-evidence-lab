"""Contrast the two-graph formulation with a transportation LP on all budget choices."""
from itertools import combinations
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def direct(data,fixed=None):
    """Dualize each rival's *real-valued* transportation problem separately."""
    from domain import Domain
    Domain.parse(data)
    starts,ends,cost = [tuple(data[k]) for k in ("start_mass","end_mass","costs")]
    n = len(starts)
    T = sum(starts)
    k = min(n,data["max_items"])
    w = data.get("max_cost")
    if w is None:
        w = sum(cost)
    gaps = set(data.get("break_after",[]))
    choices = [set(a) for count in range(k+1) for a in combinations(range(n),count)
               if sum(cost[i] for i in a)<=w]
    cells = [(l,r) for l in range(n) for r in range(l,min(n,l+data.get("width",3)))
             if not any(i in gaps for i in range(l+1,r+1))]
    scores = np.array([[int(set(range(l,r+1))<=x) for x in choices] for l,r in cells])
    m = len(choices)
    width = 1+m+m*2*n
    entries = []
    rhs = []
    for i in range(m):
        off = m+1+i*2*n
        for j,(l,r) in enumerate(cells):
            a = len(rhs)
            entries.extend(((a,off+l,-1),(a,off+n+r,-1)))
            entries.extend((a,1+int(h),-1) for h in np.flatnonzero(scores[j]))
            rhs.append(-scores[j,i])
        a = len(rhs)
        entries.append((a,0,-1.))
        entries.extend((a,off+j,v/T) for j,v in enumerate(starts+ends) if v)
        rhs.append(0.)
    lower = [0.]*m
    upper = [1.]*m
    if fixed is not None:
        lookup = {tuple(sorted(s)):j for j,s in enumerate(choices)}
        total = Fraction(0)
        for row in fixed:
            raw = row["selected"]
            if any(type(i) is not int or i<1 or i>n for i in raw):
                raise ValueError("invalid position")
            idx = tuple(sorted(i-1 for i in raw))
            if idx not in lookup:
                raise ValueError("infeasible or duplicate positions")
            prob = Fraction(str(row["probability"]))
            if prob<0:
                raise ValueError("negative probability")
            total += prob
            lower[lookup[idx]] += float(prob)
        if total != 1:
            raise ValueError("probabilities must sum to one")
        upper = lower
    bi = [(0.,1.)]+list(zip(lower,upper))+[(None,None)]*(m*2*n)
    u,v,x = zip(*entries)
    ub = coo_matrix((x,(u,v)),shape=(len(rhs),width)).tocsr()
    eq = np.zeros((1,width))
    eq[0,1:m+1] = 1.
    answer = linprog(np.eye(1,width)[0],A_ub=ub,b_ub=rhs,A_eq=eq,b_eq=[1.],bounds=bi,method='highs',
        options={"primal_feasibility_tolerance":1.e-9,"dual_feasibility_tolerance":1.e-9})
    if not answer.success:
        raise ArithmeticError(answer.message)
    return float(answer.fun)
