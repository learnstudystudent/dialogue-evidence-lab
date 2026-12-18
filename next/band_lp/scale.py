"""Integer resolution with the smallest achievable L1 perturbation of both margins.

All amounts, reduced costs, certificates and probabilities are exact. Works with
large original scores without materializing a unit for every mass coordinate.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from heapq import heappush,heappop
from pathlib import Path
import argparse
import json
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from domain import Domain,quantize,error_coefficient,error_bound


@dataclass
class Arc:
    target: int
    room: int
    cost: int
    rev: int


def _source(g,u,v,capacity,cost):
    i = len(g[u])
    g[u].append(Arc(v,capacity,cost,len(g[v])))
    g[v].append(Arc(u,0,-cost,i))
    return i


def _steps(x,T,M):
    whole,remain = divmod(x*M,T)
    if whole:
        yield whole,0
    if remain:
        yield 1,2*(T-remain)
    rest = M-whole-int(bool(remain))
    if rest:
        yield rest,2*T


def _make(s,M):
    n = len(s.a)
    g = [[] for _ in range(2*n+2)]
    arcs = {}
    for i in range(n):
        for cap,price in _steps(s.a[i],s.total,M):
            _source(g,0,i+1,cap,price)
        for cap,price in _steps(s.b[i],s.total,M):
            _source(g,n+1+i,2*n+1,cap,price)
        for j in range(i,min(n,i+s.h)):
            arcs[i,j] = _source(g,i+1,n+1+j,M,0)
            if j+1 in s.ends:
                break
    return g,arcs


def _augment(g,target):
    p = [0]*len(g)
    total = cost = runs = 0
    while total<target:
        dist = [None]*len(g)
        prev = [None]*len(g)
        dist[0] = 0
        queue = [(0,0)]
        while queue:
            distance,i = heappop(queue)
            if dist[i]!=distance:
                continue
            for j,edge in enumerate(g[i]):
                if not edge.room:
                    continue
                t = edge.target
                step = edge.cost + p[i]-p[t]
                assert step>=0
                d = distance+step
                if dist[t] is None or d<dist[t]:
                    dist[t] = d
                    prev[t] = (i,j)
                    heappush(queue,(d,t))
        if dist[-1] is None:
            raise ValueError("no feasible resolution")
        high = max(x for x in dist if x is not None)
        p = [old+(high if d is None else d) for old,d in zip(p,dist)]
        v = len(g)-1
        amount = target-total
        path = []
        while v:
            u,j = prev[v]
            path.append((u,j))
            amount = min(amount,g[u][j].room)
            v = u
        assert amount>0
        for u,j in path:
            edge = g[u][j]
            edge.room -= amount
            g[edge.target][edge.rev].room += amount
            cost += edge.cost * amount
        total += amount
        runs += 1
    assert all(arc.room>=0 and (arc.room==0 or arc.cost+p[u]>=p[arc.target])
               for u,edges in enumerate(g) for arc in edges)
    return p,cost,runs


def discrepancy(s,u):
    return sum(abs(F(x,s.total)-F(y,u.total)) for x,y in zip(s.a+s.b,u.a+u.b))


def _certificate(s,M,p,table):
    """Verify optimality independently of the path used by _augment.

    Each original segment carries the smallest possible prefix of chunks.
    If the used amount is positive the reverse residual arc must be feasible
    in reduced costs. If unused capacity is positive, so must the forward one.
    """
    n = len(s.a)
    if len(p)!=2*n+2 or any(type(v) is not int for v in p):
        raise ValueError("invalid integer potential")
    def reduced(u,v,cost,amount,capacity):
        rc = cost+p[u]-p[v]
        if not (0<=amount<=capacity and (amount==0 or rc<=0) and
                (amount==capacity or rc>=0)):
            raise ValueError("potential is not dual feasible")
    left,right = [0]*n,[0]*n
    check = set()
    for i in range(n):
        for j in range(i,min(n,i+s.h)):
            q = table.get((i,j),0)
            if type(q) is not int or q<0:
                raise ValueError("invalid arc amount")
            reduced(1+i,1+n+j,0,q,M)
            left[i]+=q
            right[j]+=q
            check.add((i,j))
            if j+1 in s.ends:
                break
    if not set(table)<=check or sum(left)!=M:
        raise ValueError("incompatible rounded witness")
    for i in range(n):
        for amount,x,u,v in ((left[i],s.a[i],0,i+1),(right[i],s.b[i],n+1+i,2*n+1)):
            for cap,cost in _steps(x,s.total,M):
                used = min(cap,amount)
                reduced(u,v,cost,used,cap)
                amount -= used
            assert amount==0
    return left,right


def project(data,M):
    if type(M) is not int or M<1:
        raise ValueError("resolution must be a positive integer")
    s = Domain.parse(data)
    g,arcs = _make(s,M)
    p,cost,runs = _augment(g,M)
    table = {(i,j):M-g[i+1][a].room for (i,j),a in arcs.items() if M>g[i+1][a].room}
    left,right = _certificate(s,M,p,table)
    new = dict(data,start_mass=left,end_mass=right)
    s1 = Domain.parse(new)
    delta = discrepancy(s,s1)
    eta = error_bound(s,delta)
    assert cost==delta*s.total*M
    floor,loose = quantize(data,M)
    assert delta<=discrepancy(s,Domain.parse(floor)) and eta<=loose
    info = dict(resolution=M, l1_mass_error=str(delta),loss_error_bound=str(eta),
        l1_coefficient=str(error_coefficient(s)),
        cumulative_floor_l1=str(discrepancy(s,Domain.parse(floor))),
        rounds=runs, dual_potential=p, rounded_witness=[[i+1,j+1,v] for (i,j),v in sorted(table.items())])
    return new,info


def verify_projection(data,result):
    s = Domain.parse(data)
    M = result["resolution"]
    if type(M) is not int or M<1:
        raise ValueError("bad resolution")
    w = result["rounded_witness"]
    if not isinstance(w,list) or any(not isinstance(z,list) or len(z)!=3 or
           any(type(j) is not int or j<=0 for j in z) for z in w):
        raise ValueError("positive integer coordinates and amounts required")
    table = {(i-1,j-1):mass for i,j,mass in w}
    if len(w)!=len(table):
        raise ValueError("duplicate witness cell")
    a,b = _certificate(s,M,result["dual_potential"],table)
    new = dict(data,start_mass=a,end_mass=b)
    delta = discrepancy(s,Domain.parse(new))
    floor,_ = quantize(data,M)
    if (result["l1_mass_error"]!=str(delta) or result["loss_error_bound"]!=str(error_bound(s,delta))
        or result["l1_coefficient"]!=str(error_coefficient(s))
        or result["cumulative_floor_l1"]!=str(discrepancy(s,Domain.parse(floor)))):
        raise ValueError("incorrect perturbation report")
    # The augmentation count is diagnostic only. Feasibility and optimality
    # follow from the witness and potentials, independently of the algorithm.
    if type(result["rounds"]) is not int or not 1<=result["rounds"]<=M:
        raise ValueError("invalid augmentation count")
    return new


def scaled_recommend(data,M,limit=100):
    """Optimize at the requested resolution, report valid original-domain bounds."""
    sys.path.insert(0,str(HERE.parent/"wide"))
    import solve as wide
    rounded,certificate = project(data,M)
    assert verify_projection(data,certificate)==rounded
    report = wide.solve(rounded,max_rounds=limit)
    wide.verify(report)
    lo,hi = map(F,report["bounds_normalized"])
    eps = F(certificate["loss_error_bound"])
    low,high = max(F(0),lo-eps),min(F(1),hi+eps)
    return dict(projection=certificate,rounded_game=report,original_problem=dict(
        bounds_normalized=list(map(str,(low,high))),strategy=report["selection"],
        proved_optimal=low==high,regret_at_most=str(high),additive_suboptimality_at_most=str(high-low)))


def large_example():
    # An integer perturbation of the six-position width-five instance.
    return dict(width=5,max_items=3,max_cost=3,costs=[1]*6,
        start_mass=[100003,200012,100009,100001,100007,0],
        end_mass=[0,200001,0,100021,100002,200008])


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("path",nargs="?",help="JSON input as in wide/solve.py, or '-' to read stdin")
    p.add_argument("--resolution",type=int,default=6)
    p.add_argument("--rounds",type=int,default=100)
    p.add_argument("--project-only",action="store_true",help="build and verify only the closest margins")
    args=p.parse_args()
    try:
        data = (large_example() if not args.path else json.loads(sys.stdin.buffer.read()
                if args.path=="-" else Path(args.path).read_bytes()))
        if args.project_only:
            instance,proof = project(data,args.resolution)
            assert verify_projection(data,proof)==instance
            result = dict(instance=instance,projection=proof)
        else:
            result = scaled_recommend(data,args.resolution,args.rounds)
        print(json.dumps(result,indent=2))
    except (TypeError,KeyError,ValueError,OSError) as e:
        p.error(str(e))
