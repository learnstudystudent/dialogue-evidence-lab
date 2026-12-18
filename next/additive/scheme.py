"""Deterministic additive approximation for bounded-width private lotteries.

The choice and attack DPs index signed profit, not the binary spending cap.
Every released distribution can be checked without replaying the learning loop.
Standard library only. All arithmetic affecting an answer is integral or rational.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate
import json
from math import ceil, isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/"band_lp"),str(ROOT/"wide")]
from solve import Instance, _ids, _mask, _residuals, score
from scale import project, verify_projection
from domain import Domain, error_coefficient


def require(ok,why):
    if not ok:
        raise ValueError(why)


def dot(u,v):
    return sum(a*b for a,b in zip(u,v,strict=True))


def round_s(history, qL, grid, z):
    """Project history/(grid*qL) onto the simplex and round by a shared shift.

    The returned entries sum to grid. Prefix errors are strictly below
    one grid unit. A shift maximizing the inner product with z is used.
    """
    order = sorted(history,reverse=True)
    total = -grid*qL
    count = 0
    for a in order:
        if count and a*count <= total:
            break
        total += a
        count += 1
    # Threshold of simplex projection in history units is total/count.
    units = [max(0,x*count-total) for x in history]
    den = count*qL
    sums = list(accumulate(units))
    assert sums[-1] == grid*den
    best = None
    for shift in sorted({(-c)%den for c in sums}):
        prev = 0
        w = []
        for c in sums:
            v = (c+shift)//den
            w.append(v-prev)
            prev = v
        key = dot(z,w)
        if best is None or key>best[0]:
            best = (key,w)
    value,result = best
    assert sum(result)==grid and min(result)>=0
    assert value*den >= dot(z,units)
    assert all(abs(a*den-b)<den for a,b in zip(accumulate(result),sums))
    return result


def points(B, gz, gs, L, grid, q):
    """One column. gz is in units of 1/(grid*B), gs in units of 1/grid."""
    if not B:
        return [0]*len(gz),[0]*len(gz)
    den = 2*L*B
    z = [min(grid,max(0,(grid*L*B+q*value)//den)) for value in gz]
    return z,round_s(gs,q*L,grid,z)


def cover(mask,lengths):
    return [tuple(int(((mask >> (r-t)) & ((2<<t)-1))==(2<<t)-1)
                  for t in range(d)) for r,d in enumerate(lengths)]


def _put(layer, state, profit, spend, x, trace):
    # Keep the lowest actual spend for each signed profit at this state.
    row = layer.setdefault(state,{})
    old = row.get(profit)
    if old is None or (spend,x)<old[:2]:
        row[profit] = (spend,x,trace)


def _pareto(layer):
    # Decreasing profit. Only strictly cheaper choices can still be useful.
    for key,row in layer.items():
        cost = None
        out = {}
        for profit in sorted(row,reverse=True):
            spent = row[profit][0]
            if cost is None or spent<cost:
                cost = spent
                out[profit] = row[profit]
        layer[key] = out


class Game:
    """A compact scan of compatible integer tables and feasible masks.

    A column lists cells shortest first. Zero-demand columns still reset
    the selected suffix when a document ends.
    """
    def __init__(self,data):
        self.ins = ins = Instance(data)
        self.lengths = []
        self.moves = []
        self.max_pending = 1
        prefix = [0]+list(accumulate(ins.end))
        pending = {()}
        width = 0
        for r in range(ins.n):
            width += 1
            self.lengths.append(width)
            first = r-width+1
            reset = ins.gaps>>r & 1
            bounds = [prefix[min(l+ins.h,ins.last[r]+1)]-prefix[r+1]
                      for l in range(first,r+1)]
            move = {}
            new = set()
            for prev in sorted(pending):
                supply = prev+(ins.start[r],)
                for left in _residuals(supply,sum(supply)-ins.end[r],bounds):
                    after = () if reset else left[int(width==ins.h):]
                    # Store demand in order r, r-1,..., i.e. by interval length.
                    used = tuple(a-b for a,b in zip(reversed(supply),reversed(left)))
                    move.setdefault(prev,[]).append((after,used))
                    new.add(after)
            require(new,"no compatible transportation path")
            self.moves.append(move)
            pending = new
            self.max_pending = max(self.max_pending,len(new))
            width = 0 if reset else min(width,ins.h-1)
        assert pending=={()}
        self.peak_states = 1

    def response(self,weights,scale=0):
        """Defense if scale=0. Otherwise maximize sum m*(scale*y-weight)."""
        ins = self.ins
        states = {((),0,0):{0:(0,0,None)}}
        for r,col in enumerate(weights):
            final = ins.gaps>>r & 1
            cost = ins.cost[r]
            nxt = {}
            if scale:
                rules = {}
                for prev,actions in self.moves[r].items():
                    rules[prev] = []
                    for after,used in actions:
                        gains = [-dot(col,used)]
                        for amount in used:
                            gains.append(gains[-1]+amount*scale)
                        rules[prev].append((after,gains,used))
            else:
                rules = {():[((),[0]+list(accumulate(col)),None)]}
            for (prev,k,t),row in states.items():
                for after,gains,used in rules.get(prev,()):
                    for profit,(spend,x,trace) in row.items():
                        link = (used,trace) if scale else None
                        _put(nxt,(after,k,0),profit+gains[0],spend,x,link)
                        if k<ins.k and spend+cost<=ins.cap:
                            suffix = 0 if final else min(t+1,ins.h-1)
                            _put(nxt,(after,k+1,suffix),profit+gains[t+1],spend+cost,x|(1<<r),link)
            _pareto(nxt)
            self.peak_states = max(self.peak_states,sum(len(row) for row in nxt.values()))
            states = nxt
        # Prefer lower spend and a deterministic order on ties.
        ans = max(((v,-b,-x,tr) for row in states.values() for v,(b,x,tr) in row.items()),
                  key=lambda q:q[:3])
        value,_,neg,path = ans
        x = -neg
        selected = cover(x,self.lengths)
        assert ins.feasible(x)
        if not scale:
            assert value==sum(dot(u,v) for u,v in zip(weights,selected))
            return value,x
        table = []
        while path is not None:
            col,path = path
            table.append(col)
        table.reverse()
        assert len(table)==ins.n
        ins.check_table(self.sparse(table))
        assert value==sum(v*(scale*f-z) for a,b,c in zip(table,weights,selected)
                          for v,z,f in zip(a,b,c))
        return value,x,tuple(table)

    @staticmethod
    def sparse(table):
        return tuple((r-j,r,v) for r,col in enumerate(table) for j,v in enumerate(col) if v)

    def zeros(self):
        return [[0]*d for d in self.lengths]


def train(game,L,grid):
    """No random numbers. Return counts of whole feasible actions on both sides."""
    q = isqrt(game.ins.h-1)+1
    demands = game.ins.end
    gx,gs = game.zeros(),game.zeros()
    attackers,defenders = Counter(),Counter()
    for _ in range(L*L):
        z,s = zip(*(points(b,x,w,L,grid,q) for b,x,w in zip(demands,gx,gs)))
        _,y,table = game.response(z,grid)
        _,x = game.response([[amount*b for amount in col] for b,col in zip(demands,s)])
        attackers[table,y] += 1
        defenders[x] += 1
        for r,flags in enumerate(cover(x,game.lengths)):
            b = demands[r]
            if not b:
                continue
            for j,f in enumerate(flags):
                gx[r][j] += grid*table[r][j]-b*s[r][j]
                gs[r][j] += z[r][j]-grid*f
    return defenders,attackers


def _count(a):
    require(type(a) is int and a>0,"positive integer required")
    return a


def distributions(game,defenders,attackers):
    return dict(
        choices=[dict(selected=_ids(x),count=m) for x,m in sorted(defenders.items())],
        scenarios=[dict(table=[[i+1,j+1,v] for i,j,v in game.sparse(table)],
                        rival=_ids(y),count=m)
                   for (table,y),m in sorted(attackers.items())])


def gap(game,witness,N):
    """Check actions and compute the exact gap for two empirical strategies."""
    ins = game.ins
    coverage = game.zeros()
    counts = game.zeros()
    mass = 0
    for row in witness["choices"]:
        m = _count(row["count"])
        mass += m
        x = _mask(row["selected"],ins.n)
        require(ins.feasible(x),"infeasible defender")
        for r,flags in enumerate(cover(x,game.lengths)):
            for j,v in enumerate(flags):
                coverage[r][j] += m*v
    require(mass==N,"defender count mismatch")
    mass = baseline = 0
    for row in witness["scenarios"]:
        m = _count(row["count"])
        mass += m
        y = _mask(row["rival"],ins.n)
        require(ins.feasible(y),"infeasible rival")
        data = row["table"]
        require(type(data) is list and all(type(a) is list and len(a)==3 and
                all(type(v) is int and v>0 for v in a) for a in data),"bad table entry")
        table = [(i-1,j-1,v) for i,j,v in data]
        ins.check_table(table)
        baseline += m*score(table,y)
        for l,r,v in table:
            counts[r][r-l] += m*v
    require(mass==N,"scenario count mismatch")
    high,y,p = game.response(coverage,N)
    earned,x = game.response(counts)
    lo = F(baseline-earned,N*ins.total)
    hi = F(high,N*ins.total)
    require(-1<=lo<=hi<=1 and hi>=0,"inconsistent response certificate")
    return lo,hi


def result(game,projection,witness,L,grid):
    _count(L)
    _count(grid)
    t = L*L
    low,upper = gap(game,witness,t)
    eta = F(projection["loss_error_bound"])
    q = isqrt(game.ins.h-1)+1
    bound = F(7*q,4*L)+F(2,grid)
    require(upper-low<=bound,"computed gap exceeds announced uniform bound")
    a,b = max(F(0),low-eta),min(F(1),upper+eta)
    return dict(
        iterations=t,
        theory_gap=str(bound),
        empirical_gap=str(upper-low),
        projected_lower_raw=str(low),
        projected_loss=str(upper),
        original_value_bounds=list(map(str,(a,b))),
        returned_loss_at_most=str(b),
        additive_error_at_most=str(b-a),
        a_priori_error_at_most=str(min(1,bound+2*eta)))


def check(report):
    """Validate the numerical promises, not the trace of a particular learner."""
    Instance(report["input"])
    p = report["projection"]
    data = verify_projection(report["input"],p)
    game = Game(data)
    details = result(game,p,report["witness"],report["L"],report["grid"])
    require(report["bounds"]==details,"reported bounds differ from re-evaluation")
    return details


def solve(data,M,L,grid=None):
    Instance(data)
    _count(L)
    grid = 2*L if grid is None else _count(grid)
    rounded,proof = project(data,M)
    require(verify_projection(data,proof)==rounded,"bad projection")
    game = Game(rounded)
    witness = distributions(game,*train(game,L,grid))
    bounds = result(game,proof,witness,L,grid)
    return dict(input=data,L=L,grid=grid,projection=proof,witness=witness,bounds=bounds)


def plan(data,target):
    """Conservative worst-case settings, not a prediction of runtime."""
    ins = Instance(data)
    eps = F(target)
    require(0<eps<=1,"target must lie in (0,1]")
    q = isqrt(ins.h-1)+1
    c = int(2*error_coefficient(Domain.parse(data)))
    M = min(ins.total,max(1,ceil(2*c*ins.n/eps)))
    L = ceil(7*q/eps)
    grid = ceil(8/eps)
    err = F(7*q,4*L)+F(2,grid)+(F(0) if M==ins.total else F(c*ins.n,M))
    assert err<=eps
    return dict(M=M,L=L,grid=grid,iterations=L*L,error_bound=str(err))


def example():
    from scale import large_example
    unit = 10**30
    return dict(large_example(),costs=[unit+j for j in (1,7,9,3,5,8)],
                max_cost=3*unit+16)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path",nargs="?",help="JSON in the same format as wide/solve.py, or '-' for stdin")
    parser.add_argument("--resolution",type=int,default=6)
    parser.add_argument("--L",type=int,default=12,help="square root of the number of steps")
    parser.add_argument("--grid",type=int,help="FTRL quantization denominator (default 2L)")
    parser.add_argument("--full",action="store_true",help="include the complete checkable certificate")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--plan",help="show conservative settings for a rational tolerance, without solving")
    group.add_argument("--verify",help="verify a JSON report saved with --full")
    args = parser.parse_args()
    try:
        def read(name):
            return json.loads(sys.stdin.buffer.read() if name=="-" else Path(name).read_bytes())
        if args.verify:
            require(not args.path,"pass only the file to --verify")
            out = check(read(args.verify))
        else:
            inputs = example() if not args.path else read(args.path)
            if args.plan:
                out = plan(inputs,args.plan)
            else:
                report = solve(inputs,args.resolution,args.L,args.grid)
                check(report)
                out = report if args.full else dict(
                    rounded_mass=report["projection"]["resolution"],
                    bounds=report["bounds"],choices=report["witness"]["choices"])
        print(json.dumps(out,indent=2))
    except (TypeError,IndexError,KeyError,ZeroDivisionError,ValueError,OSError) as exc:
        parser.error(str(exc))
