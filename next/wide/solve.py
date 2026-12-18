"""Exact private lotteries for a single unknown interval of arbitrary bounded width.

No third-party dependencies. Run this file directly for the three six-position
examples, with --full for certificates or with --verify FILE to check them.
JSON positions are 1-based. Python masks, arc coordinates and gaps are 0-based.
"""
from __future__ import annotations

import argparse
import json
import sys
from collections import deque
from dataclasses import dataclass
from fractions import Fraction as F
from math import gcd, lcm
from pathlib import Path


def _check(ok, reason):
    if not ok:
        raise ValueError(reason)


def _natural(x):
    return type(x) is int and x >= 0


def _mask(ids, n):
    _check(type(ids) is list and all(type(i) is int and 1 <= i <= n for i in ids)
           and len(set(ids)) == len(ids), "expected distinct 1-based positions")
    return sum(1 << (i-1) for i in ids)


def _ids(x):
    return [i+1 for i in range(x.bit_length()) if x >> i & 1]


def _block(l, r):
    return ((1 << (r-l+1))-1) << l


def score(table, x):
    """Coverage mass, with no normalization."""
    return sum(v for l,r,v in table if not _block(l,r) & ~x)


class Instance:
    """Input validation, FIFO feasible table and future endpoint capacities."""
    def __init__(self, data):
        required = {"start_mass","end_mass","costs","max_items"}
        extra = {"break_after","max_cost","width"}
        _check(isinstance(data,dict) and required <= data.keys() <= required | extra,
               "see README.md for the input keys")
        s,e,c = (data[k] for k in ("start_mass","end_mass","costs"))
        _check(all(type(a) is list and all(map(_natural,a)) for a in (s,e,c))
               and len(s)==len(e)==len(c)>0, "expected equally long nonempty integer arrays")
        self.n = n = len(s)
        self.total = sum(s)
        _check(sum(e)==self.total>0, "endpoint totals must agree and be positive")
        self.start,self.end,self.cost = tuple(s),tuple(e),tuple(c)
        width = data.get("width",3)
        k,B = data["max_items"], data.get("max_cost")
        _check(_natural(width) and width>0 and _natural(k) and (B is None or _natural(B)),
               "invalid width or budget")
        self.h,self.k = min(width,n),min(k,n)
        self.cap = sum(c) if B is None else B
        # Remove the spend dimension if the word budget cannot bind.
        self.fee = self.cost if self.cap < sum(sorted(c, reverse=True)[:self.k]) else (0,)*n
        self.gaps = _mask(data.get("break_after",[]),n) | (1 << (n-1))
        self.unit = gcd(*s,*e)
        self.fifo = self._canonical()
        self.prefix = [0]
        for v in self.end:
            self.prefix.append(self.prefix[-1] + v // self.unit)
        boundary = n-1
        self.last = [0]*n
        for i in range(n-1,-1,-1):
            if self.gaps >> i & 1:
                boundary = i
            self.last[i] = boundary
        self.data = dict(start_mass=list(s),end_mass=list(e),costs=list(c),
                         max_items=k,max_cost=B,width=width,
                         break_after=_ids(self.gaps & ((1 << (n-1))-1)))

    def _canonical(self):
        supply = deque()
        arcs = []
        for r,(a,b) in enumerate(zip(self.start,self.end)):
            if a:
                supply.append([r,a])
            while b:
                _check(supply, "endpoints out of order")
                l,v = supply[0]
                q = min(v,b)
                arcs.append((l,r,q))
                b -= q
                if q==v:
                    supply.popleft()
                else:
                    supply[0][1] -= q
            _check(not supply or (supply[0][0] > r-self.h+1 and not (self.gaps >> r & 1)),
                   "some start must cross a break or the width limit")
        return tuple(arcs)

    def feasible(self,x):
        return (_natural(x) and x.bit_length()<=self.n and x.bit_count()<=self.k and
                sum(c for i,c in enumerate(self.cost) if x >> i & 1)<=self.cap)

    def check_table(self,table):
        a,b,seen = [0]*self.n,[0]*self.n,set()
        for l,r,m in table:
            _check(all(map(_natural,(l,r,m))) and l<=r<self.n and m>0 and r-l<self.h
                   and r<=self.last[l] and (l,r) not in seen, "bad interval")
            a[l]+=m
            b[r]+=m
            seen.add((l,r))
        _check(tuple(a)==self.start and tuple(b)==self.end, "wrong marginals")


def _keep(layer,key,value,path):
    if key not in layer or value>layer[key][0]:
        layer[key] = value,path


def pack(ins, table):
    """Best feasible selection on a table of nonnegative integer weights."""
    ending = [[0]*(min(r+1,ins.h)+1) for r in range(ins.n)]
    for l,r,m in table:
        ending[r][r-l+1] += m
    old = {(0,0,0):(0,0)}
    for r,gain in enumerate(ending):
        for j in range(1,len(gain)):
            gain[j] += gain[j-1]
        nxt = {}
        c,reset = ins.fee[r],ins.gaps >> r & 1
        for (k,b,t),(value,mask) in old.items():
            _keep(nxt,(k,b,0),value,mask)
            if k<ins.k and b+c<=ins.cap:
                tail = 0 if reset else min(t+1,ins.h-1)
                _keep(nxt,(k+1,b+c,tail),value+gain[t+1],mask | (1 << r))
        old = nxt
    return max(old.values(),key=lambda pair:pair[0])


def _residuals(supply, left, bound):
    """All remaining starts with given total and prefix deadline bounds.

    Use an explicit stack. At the last position or forced zeros the next
    coordinate is determined, even for very large integer masses.
    """
    m = len(supply)
    pending = sum(supply)
    if not 0<=left<=pending or left>bound[-1]:
        return
    if not left:
        yield (0,)*m
        return
    residual = [0]*m
    stack = []
    i = kept = 0
    while True:
        if i==m:
            yield tuple(residual)
        else:
            pending -= supply[i]
            lo = max(0,left-kept-pending)
            hi = min(supply[i],left-kept,bound[i]-kept)
            if lo<=hi:
                residual[i] = lo
                stack.append((i,kept,pending,hi))
                i += 1
                kept += lo
                continue
        while stack:
            i,kept,pending,hi = stack.pop()
            if residual[i] < hi:
                residual[i] += 1
                stack.append((i,kept,pending,hi))
                kept += residual[i]
                i += 1
                break
        else:
            return


def _scale(dist):
    _check(dist and all(isinstance(p,F) and p>0 for p,_ in dist)
           and sum(p for p,_ in dist)==1, "probabilities must be positive fractions summing to one")
    d = lcm(*(p.denominator for p,_ in dist))
    return d, [(int(p*d),x) for p,x in dist]


@dataclass(frozen=True)
class Row:
    table: tuple
    rival: int
    best: int


def attack(ins, pi):
    """One joint best response (one table and one selection) against a lottery."""
    D,weights = _scale(pi)
    _check(all(ins.feasible(x) for p,x in pi), "infeasible lottery selection")
    # pending -> {(items, spend, tail): (value, (rival mask, reverse arc list))}
    old = {():{(0,0,0):(0,(0,None))}}
    for r in range(ins.n):
        nxt = {}
        reset,c = ins.gaps >> r & 1,ins.fee[r]
        length = len(next(iter(old)))+1
        first = r+1-length
        # For each unconsumed start the remaining earlier starts must all
        # finish by that start's deadline. The oldest expires at full width.
        bounds = [ins.prefix[min(l+ins.h,ins.last[r]+1)]-ins.prefix[r+1]
                  for l in range(first,r+1)]
        mass = ins.start[r] // ins.unit
        need = ins.end[r] // ins.unit
        covered = [sum(p for p,x in weights if not _block(l,r) & ~x)
                   for l in range(first,r+1)]
        for prev,states in old.items():
            supply = prev+(mass,)
            for res in _residuals(supply,sum(supply)-need,bounds):
                after = () if reset else res[int(length==ins.h):]
                dest = nxt.setdefault(after,{})
                spent = [s-a for s,a in zip(supply,res)]
                arcs = tuple((first+j,r,v*ins.unit) for j,v in enumerate(spent) if v)
                gain = [-sum(p*v for p,v in zip(covered,spent))]
                for v in reversed(spent):
                    gain.append(gain[-1]+D*v)
                for (k,b,t),(value,(y,trace)) in states.items():
                    link = (arcs,trace) if arcs else trace
                    _keep(dest,(k,b,0),value+gain[0],(y,link))
                    if k<ins.k and b+c<=ins.cap:
                        tail = 0 if reset else min(t+1,ins.h-1)
                        _keep(dest,(k+1,b+c,tail),value+gain[t+1],(y | (1 << r),link))
        _check(nxt, "empty transition layer")
        old = nxt
    num,(y,trace) = max(old[()].values(),key=lambda pair:pair[0])
    blocks = []
    while trace is not None:
        arcs,trace = trace
        blocks.append(arcs)
    table = tuple(a for row in reversed(blocks) for a in row)
    ins.check_table(table)
    best = score(table,y)
    value = F(num*ins.unit,D)
    _check(best-sum(p*score(table,x) for p,x in pi)==value and
           0<=value<=ins.total and ins.feasible(y), "inconsistent primal bound")
    return value, Row(table,y,best)


def defend(ins,sigma):
    """Best fixed response to the opponent's distribution over attack rows."""
    d,scaled = _scale(sigma)
    joint = {}
    constant = 0
    for p,row in scaled:
        constant += p*row.best
        for l,r,m in row.table:
            joint[l,r] = joint.get((l,r),0)+p*m
    best,x = pack(ins,tuple((l,r,m) for (l,r),m in joint.items()))
    lower = F(constant-best,d)
    _check(0<=lower<=ins.total and ins.feasible(x) and
           lower==sum(q*(row.best-score(row.table,x)) for q,row in sigma), "inconsistent dual bound")
    return lower,x


class _Game:
    """Exact matrix-game simplex with optional reuse of a basis after expansion.

    For nonnegative payoffs, shift by 1 and solve max sum(z) with Cz<=1,z>=0.
    Keep a positive common denominator and integer basis minors throughout.
    """
    def __init__(self,payoff):
        m,n = len(payoff),len(payoff[0])
        self.tab = [[v+1 for v in row]+[int(j==i) for j in range(m)]+[1]
                    for i,row in enumerate(payoff)]
        self.tab.append([-1]*n+[0]*(m+1))
        self.cols = list(range(n))
        self.slacks = list(range(n,n+m))
        self.basis = self.slacks.copy()
        self.den = 1

    def pivot(self,out,col):
        row = self.tab[out]
        self.basis[out] = col
        pivot = row[col]
        sign = 1 if pivot>0 else -1
        for r,line in enumerate(self.tab):
            if r==out:
                continue
            lead = line[col]
            new = []
            for u,v in zip(line,row):
                q,rem = divmod(sign*(pivot*u-lead*v),self.den)
                if rem:
                    raise ArithmeticError("inexact tableau division")
                new.append(q)
            self.tab[r] = new
        if sign<0:
            self.tab[out] = [-v for v in row]
        self.den = abs(pivot)

    def grow(self,payoff):
        """Insert one attack constraint, restore feasibility, then add one column."""
        m,n = len(self.slacks),len(self.cols)
        _check(m<=len(payoff)<=m+1 and n<=len(payoff[0])<=n+1,"invalid expansion")
        if len(payoff)>m:
            new = m+n
            for row in self.tab:
                row.insert(-1,0)
            raw = [0]*new+[1,1]
            for j,v in zip(self.cols,payoff[m]):
                raw[j]=v+1
            reduced = [v*self.den for v in raw]
            for i,b in enumerate(self.basis):
                if raw[b]:
                    reduced = [u-raw[b]*v for u,v in zip(reduced,self.tab[i])]
            self.tab.insert(-1,reduced)
            self.basis.append(new)
            self.slacks.append(new)
            # Prior reduced costs remain dual-feasible. Use dual Bland pivots.
            while True:
                out = min((i for i in range(m+1) if self.tab[i][-1]<0),
                          key=self.basis.__getitem__,default=None)
                if out is None:
                    break
                row,obj = self.tab[out],self.tab[-1]
                options = ((F(obj[j],-a),j) for j,a in enumerate(row[:-1]) if a<0)
                _,col = min(options)
                self.pivot(out,col)
        if len(payoff[0])>n:
            # The slack columns hold B^{-1}, scaled by the common denominator.
            v = [line[n]+1 for line in payoff]
            self.cols.append(len(self.tab[-1])-1)
            for row in self.tab:
                row.insert(-1,sum(row[j]*a for j,a in zip(self.slacks,v)))
            self.tab[-1][-2] -= self.den

    def optimum(self,payoff):
        """Primal Bland pivots, followed by a direct saddle point check."""
        tab = self.tab
        while True:
            col = next((c for c,v in enumerate(tab[-1][:-1]) if v<0),None)
            if col is None:
                break
            out = None
            for r in range(len(self.basis)):
                line = tab[r]
                if line[col]<=0:
                    continue
                if out is not None:
                    cmp = line[-1]*tab[out][col] - tab[out][-1]*line[col]
                    if cmp>0 or (cmp==0 and self.basis[out]<self.basis[r]):
                        continue
                out = r
            _check(out is not None,"unbounded restricted game")
            self.pivot(out,col)
        size = tab[-1][-1]
        basic = {j:tab[i][-1] for i,j in enumerate(self.basis)}
        x = [F(basic.get(j,0),size) for j in self.cols]
        y = [F(tab[-1][j],size) for j in self.slacks]
        value = F(self.den,size)-1
        _check(sum(x)==sum(y)==1 and min(x+y)>=0
               and max(sum(p*v for p,v in zip(x,row)) for row in payoff)==value
               and min(sum(p*v for p,v in zip(y,col)) for col in zip(*payoff))==value,
               "bad restricted equilibrium")
        return value,x,y


def equilibrium(payoff):
    return _Game(payoff).optimum(payoff)


def _describe(row):
    return dict(rival=_ids(row.rival),rival_score=row.best,
                intervals=[[l+1,r+1,m] for l,r,m in row.table])


def _report(ins,rounds,primal,dual):
    hi,pi,worst = primal
    lo,sigma,response = dual
    return dict(instance=ins.data, total_mass=ins.total, rounds=rounds,
                optimal=hi==lo, bounds_mass=[str(lo),str(hi)],
                bounds_normalized=[str(lo/ins.total),str(hi/ins.total)],
                selection=[dict(probability=str(p),selected=_ids(x)) for p,x in pi],
                worst_case=dict(**_describe(worst),expected_score=str(worst.best-hi)),
                opponent=[dict(probability=str(p),**_describe(row)) for p,row in sigma],
                best_fixed_response=_ids(response))


def solve(ins, max_rounds=None, *, warm=False):
    """Double oracle with exact, globally valid bounds at every round."""
    if not isinstance(ins,Instance):
        ins = Instance(ins)
    _check(max_rounds is None or _natural(max_rounds) and max_rounds>0,
           "max_rounds must be positive or None")
    base,x = pack(ins,ins.fifo)
    rows,cols = [Row(ins.fifo,x,base)],[x]
    tables = {ins.fifo}
    primal=dual=lp=None
    it = 0
    while True:
        it += 1
        matrix = [[row.best-score(row.table,x) for x in cols] for row in rows]
        if lp is None or not warm:
            lp = _Game(matrix)
        else:
            lp.grow(matrix)
        v,a,b = lp.optimum(matrix)
        pi = [(p,x) for p,x in zip(a,cols) if p]
        sigma = [(q,r) for q,r in zip(b,rows) if q]
        hi,worst = attack(ins,pi)
        lo,response = defend(ins,sigma)
        _check(lo<=v<=hi, "inconsistent responses")
        if primal is None or hi<primal[0]:
            primal = hi,pi,worst
        if dual is None or lo>dual[0]:
            dual = lo,sigma,response
        _check(dual[0]<=primal[0],"dual bound above primal")
        if dual[0]==primal[0] or it==max_rounds:
            return _report(ins,it,primal,dual)
        if hi>v:
            _check(worst.table not in tables, "repeated improving row")
            tables.add(worst.table)
            rows.append(worst)
        if lo<v:
            _check(response not in cols, "repeated improving selection")
            cols.append(response)


def _prob(p):
    _check(type(p) is str,"expected an exact probability string")
    return F(p)


def _row(ins,entry):
    arcs = []
    for l,r,v in entry["intervals"]:
        _check(_natural(l) and _natural(r),"invalid coordinates")
        arcs.append((l-1,r-1,v))
    table = tuple(arcs)
    ins.check_table(table)
    y = _mask(entry["rival"],ins.n)
    best = entry["rival_score"]
    _check(_natural(best) and ins.feasible(y)
           and best==score(table,y)==pack(ins,table)[0], "rival is not optimal on the table")
    return Row(table,y,best)


def verify(report):
    """Validate feasibility and both extrema. The solver history is not needed."""
    ins = Instance(report["instance"])
    _check(_natural(report["total_mass"]) and report["total_mass"]==ins.total, "bad total")
    pi = [(_prob(it["probability"]),_mask(it["selected"],ins.n)) for it in report["selection"]]
    sigma = [(_prob(it["probability"]),_row(ins,it)) for it in report["opponent"]]
    witness = _row(ins,report["worst_case"])
    response = _mask(report["best_fixed_response"],ins.n)
    _check(ins.feasible(response), "infeasible fixed response")
    hi,_ = attack(ins,pi)
    lo,_ = defend(ins,sigma)
    expected = sum(p*score(witness.table,x) for p,x in pi)
    _check(report["worst_case"]["expected_score"]==str(expected) and
           witness.best-expected==hi, "wrong upper-bound witness")
    _check(sum(q*(r.best-score(r.table,response)) for q,r in sigma)==lo,
           "wrong lower-bound response")
    _check(lo<=hi and report["bounds_mass"]==[str(lo),str(hi)]
           and report["bounds_normalized"]==[str(lo/ins.total),str(hi/ins.total)]
           and report["optimal"] is (lo==hi), "wrong optimality claim")
    return lo,hi


def examples():
    for h,k,a,b in [(4,2,"112344","234456"),(5,3,"122345","224566"),(6,3,"112244","244566")]:
        yield dict(width=h, max_items=k, max_cost=k, costs=[1]*6,
                   start_mass=[a.count(str(i)) for i in range(1,7)],
                   end_mass=[b.count(str(i)) for i in range(1,7)])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("path",nargs="?",help="one instance JSON path, or - for stdin")
    ap.add_argument("--warm",action="store_true",help="reuse exact bases after adding rows and columns")
    ap.add_argument("--full",action="store_true",help="print full certificates for all three examples")
    ap.add_argument("--verify",metavar="FILE",help="audit previously emitted JSON, or - for stdin")
    ap.add_argument("--max-rounds",type=int,help="optional positive round cap; inspect optimal and bounds_mass")
    args = ap.parse_args()
    if args.verify and (args.path or args.full or args.warm or args.max_rounds is not None):
        ap.error("use --verify alone")
    def read(name):
        return json.loads(sys.stdin.buffer.read() if name=="-" else Path(name).read_bytes())
    try:
        if args.verify:
            reports = read(args.verify)
            if not isinstance(reports,list):
                reports = [reports]
            _check(reports,"empty certificate file")
            checks = [verify(item) for item in reports]
            for i,(lo,hi) in enumerate(checks,1):
                print("verified",i,"lower",lo,"upper",hi,"optimal",lo==hi)
        elif args.path:
            report = solve(read(args.path),args.max_rounds,warm=args.warm)
            verify(report)
            print(json.dumps(report,indent=2))
        else:
            reports = [solve(d,args.max_rounds,warm=args.warm) for d in examples()]
            for r in reports:
                lo,hi = verify(r)
                if not args.full:
                    print("h",r["instance"]["width"],"bounds",lo,hi,"rounds",r["rounds"],
                          "lottery",[(e["probability"],e["selected"]) for e in r["selection"]])
            if args.full:
                print(json.dumps(reports,indent=2))
    except (ValueError,TypeError,KeyError,ArithmeticError,OSError) as exc:
        ap.error(str(exc))


if __name__=="__main__":
    main()
