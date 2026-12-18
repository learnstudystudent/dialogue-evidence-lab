"""An independent network-flow LP for exact-width mixed regret on small instances.

This implementation constructs *both* DAGs and a single linear program. It uses
floating point for the LP only. Use wide/solve.py for exact rational solutions.
See README for precise limits, state complexity, and rounding error guarantees.
"""
from dataclasses import dataclass
from math import isfinite
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog


from domain import Domain, quantize


def _balance(options, need, expire):
    """Enumerate all legally consumed vectors at one right endpoint."""
    # A stack of partial residuals. Begin at the oldest open left endpoint.
    suffix = [0]*(len(options)+1)
    for j in range(len(options)-1,-1,-1):
        suffix[j] = suffix[j+1]+options[j]
    if suffix[0]<need:
        return
    # The third field is the next sibling value, avoiding a huge materialized
    # range even when original scores are large.
    stack = [((),need,None)]
    while stack:
        take,left,first = stack.pop()
        j = len(take)
        if j==len(options):
            if left==0:
                yield take
            continue
        lo = options[j] if j<expire else max(0,left-suffix[j+1])
        hi = min(options[j],left)
        d = hi if first is None else first
        if d>=lo:
            if d>lo:
                stack.append((take,left,d-1))
            stack.append((take+(d,),left-d,None))


@dataclass
class Network:
    n: int
    edges: list
    source: int
    sink: int


def _graph(s,attack,edge_limit):
    root = ((),0,0,0)
    prev = {root:0}
    nodes = 1
    edges = []
    for r in range(len(s.a)):
        here = {}
        final = r+1 in s.ends
        for (carry,k,b,t),u in prev.items():
            if attack:
                ii = carry + (s.a[r],)
                expire = len(ii) if final else int(len(ii)==s.h)
                acts = _balance(ii,s.b[r],expire)
            else:
                acts = ((),)
            for consumption in acts:
                if attack:
                    v2 = tuple(x-y for x,y in zip(ii,consumption))[expire:]
                    parts = tuple((r*s.h+j,a) for j,a in enumerate(reversed(consumption)) if a)
                else:
                    v2 = ()
                for flag in (0,1):
                    count,spend = k+flag,b+s.c[r]*flag
                    if count>s.k or spend>s.B:
                        continue
                    tail = min(t+1,s.h-1) if flag and not final else 0
                    key = (v2,count,spend,tail)
                    if key not in here:
                        here[key] = nodes
                        nodes += 1
                    if attack:
                        gained = sum(a for j,a in parts if flag and j%s.h<=t)
                        feat = parts
                    else:
                        gained = 0
                        feat = tuple((r*s.h+j,1) for j in range(t+1)) if flag else ()
                    edges.append((u,here[key],gained,feat))
                    if edge_limit is not None and len(edges)>edge_limit:
                        raise ValueError("too many transitions for explicit LP, reduce M or use wide/solve.py")
        if not here:
            raise ValueError("empty layer")
        prev = here
    for state,u in prev.items():
        assert not state[0]
        edges.append((u,nodes,0,()))
    # States without a feasible continuation need no potential in the LP.
    reach = {nodes}
    for u,v,_,_ in reversed(edges):
        if v in reach:
            reach.add(u)
    assert 0 in reach
    renumber = {i:j for j,i in enumerate(sorted(reach))}
    arcs = [(renumber[u],renumber[v],z,f) for u,v,z,f in edges if v in reach]
    return Network(len(reach),arcs,0,renumber[nodes])


def _sparse(entries,rows,cols):
    i,j,v = zip(*entries)
    return coo_matrix((v,(i,j)),shape=(rows,cols)).tocsr()


def _longest(g,length):
    v = np.full(g.n,-np.inf)
    v[g.source] = 0
    for u,w,score,features in g.edges:
        v[w] = max(v[w],v[u]+length(score,features))
    return float(v[g.sink])


def solve(data,edge_limit=350000):
    """Solve the normalized LP; return the value, two residuals and graph sizes."""
    s = Domain.parse(data)
    d = _graph(s,False,edge_limit)
    a = _graph(s,True,edge_limit)
    off = len(d.edges)
    features = len(s.a)*s.h
    p0 = off+features
    width = p0+a.n
    E = []
    rhs = np.zeros(d.n+features)
    rhs[0],rhs[d.sink] = 1.,-1.
    for i,(u,v,_,part) in enumerate(d.edges):
        E.extend(((u,i,1.),(v,i,-1.)))
        E.extend((d.n+j,i,-1.) for j,_ in part)
    E.extend((d.n+j,off+j,1.) for j in range(features))
    A = []
    beta = []
    for row,(u,v,reward,part) in enumerate(a.edges):
        A.extend(((row,p0+u,1.),(row,p0+v,-1.)))
        A.extend((row,off+j,-wt/s.total) for j,wt in part)
        beta.append(-reward/s.total)
    obj = np.zeros(width)
    obj[-1] = 1.
    eq = _sparse(E,len(rhs),width)
    ub = _sparse(A,len(beta),width)
    answer = linprog(obj,A_ub=ub,b_ub=beta,A_eq=eq,b_eq=rhs,method="highs",
        bounds=[(0,1)]*p0+[(0,0)]+[(None,None)]*(a.n-1),
        options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
    if not answer.success:
        raise ArithmeticError(answer.message)
    f = answer.x[off:p0]
    length = lambda y,part:(y-sum(f[j]*v for j,v in part))/s.total
    best = _longest(a,length)
    residual = float(max(np.abs(eq@answer.x-rhs).max(),(ub@answer.x-beta).max(),
                         abs(best-answer.fun)))
    # Dual edge multipliers are a distribution on adversarial paths.
    # Recompute the best response without trusting the reported objective.
    mass = -answer.ineqlin.marginals
    cover = np.zeros(features)
    flow = np.zeros(a.n)
    reward = 0.
    for t,(u,v,y,part) in zip(mass,a.edges):
        flow[u]+=t
        flow[v]-=t
        reward+=t*y/s.total
        for j,value in part:
            cover[j]+=t*value/s.total
    flow[a.source]-=1.
    flow[a.sink]+=1.
    payoff = _longest(d,lambda y,part:sum(cover[j] for j,_ in part))
    other = reward-payoff
    dual_residual = float(max(abs(answer.fun-other),np.abs(flow).max(),-mass.min()))
    if not (isfinite(residual) and isfinite(dual_residual) and
            max(residual,dual_residual)<1e-7 and -1e-7<=answer.fun<=1+1e-7):
        raise ArithmeticError((answer.fun,residual,dual_residual))
    return dict(normalized_value=float(answer.fun),primal_error=residual,
                dual_error=dual_residual,attack_nodes=a.n,attack_edges=len(a.edges),
                defense_nodes=d.n,defense_edges=len(d.edges),features=features)


def instance(h):
    specs = {4:("112344","234456",2),5:("122345","224566",3),6:("112244","244566",3)}
    s,e,k = specs[h]
    return dict(start_mass=[s.count(i) for i in "123456"],
                end_mass=[e.count(i) for i in "123456"],costs=[1]*6,max_items=k,width=h)


if __name__=="__main__":
    for h in (4,5,6):
        result = solve(instance(h))
        print(h, "mass",round(6*result["normalized_value"],9),result)
