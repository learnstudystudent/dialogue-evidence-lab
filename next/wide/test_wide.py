"""Exact exhaustive audits for solve.py. Default checks need only CPython."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
from random import Random
import argparse
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from solve import Instance, Row, solve, verify, attack, defend, examples, equilibrium, _residuals


def cells(n,h,breaks):
    return [(i,j) for i in range(1,n+1) for j in range(i,min(n+1,i+h))
            if not any(i<=d<j for d in breaks)]


def record(n,h,blocks,breaks,c,k,W):
    return dict(width=h,max_items=k,max_cost=W,costs=c,break_after=breaks,
                start_mass=[sum(i==l for l,r in blocks) for i in range(1,n+1)],
                end_mass=[sum(i==r for l,r in blocks) for i in range(1,n+1)])


def _expanded(a):
    return [j+1 for j,v in enumerate(a) for i in range(v)]


def tables(s,e,allowed):
    starts = _expanded(s)
    assert len(starts)==sum(e)<=6
    return sorted({tuple(sorted(zip(starts,p))) for p in set(permutations(_expanded(e)))
                   if all(z in allowed for z in zip(starts,p))})


def scores(d):
    """Literal coverage. Enumerate all real-game vertices via labeled endpoints."""
    n = len(d["costs"])
    T = tables(d["start_mass"],d["end_mass"],set(cells(n,d["width"],d["break_after"])))
    picks = [tuple(i+1 for i in range(n) if bits[i]) for bits in product((0,1),repeat=n)
             if sum(bits)<=d["max_items"] and (d["max_cost"] is None or
             sum(x*c for x,c in zip(bits,d["costs"]))<=d["max_cost"])]
    value = [[sum(set(range(l,r+1))<=set(X) for l,r in law) for X in picks] for law in T]
    regret = [[max(row)-v for v in row] for row in value]
    return T,picks,regret,value


def to_int(X):
    return sum(2**(i-1) for i in X)


def raw_table(blocks):
    return tuple((l-1,r-1,m) for (l,r),m in sorted(Counter(blocks).items()))


def audit(d,rng):
    """Use the solver's proposed probabilities, then check all rows & columns independently."""
    T,X,a,v = scores(d)
    report = solve(d)
    lo,hi = verify(json.loads(json.dumps(report)))
    assert lo==hi and report["optimal"]
    assert verify(solve(d,warm=True))==(lo,hi)
    pi = [(F(t["probability"]),X.index(tuple(t["selected"]))) for t in report["selection"]]
    sigma = []
    for t in report["opponent"]:
        pairs = tuple(sorted((l,r) for l,r,w in t["intervals"] for i in range(w)))
        j = T.index(pairs)
        assert max(v[j])==v[j][X.index(tuple(t["rival"]))]
        sigma.append((F(t["probability"]),j))
    assert sum(p for p,_ in pi)==sum(p for p,_ in sigma)==1
    # Complete matrix certificate, without relying on game pivots or structural formulas.
    assert all(sum(p*row[j] for p,j in pi)<=hi for row in a)
    assert all(sum(q*col[i] for q,i in sigma)>=lo for col in zip(*a))
    if d["width"]<=2:
        assert len(T)==1 and hi==0
    # Separately check both oracles on non-equilibrium lotteries.
    def lottery(n):
        ix = rng.sample(range(n),rng.randint(1,min(n,6)))
        weights = [rng.randint(1,50) for j in ix]
        return [(F(t,sum(weights)),j) for t,j in zip(weights,ix)]
    ins = Instance(d)
    p = lottery(len(X))
    upper,y = attack(ins,[(q,to_int(X[j])) for q,j in p])
    assert upper==max(sum(q*row[j] for q,j in p) for row in a)
    z = tuple(sorted((l+1,r+1) for l,r,m in y.table for _ in range(m)))
    j = T.index(z)
    assert max(v[j])==v[j][list(map(to_int,X)).index(y.rival)]
    q = lottery(len(T))
    opponent = [(b,Row(raw_table(T[j]),to_int(X[v[j].index(max(v[j]))]),max(v[j]))) for b,j in q]
    lower,resp = defend(ins,opponent)
    assert lower==min(sum(b*col[j] for b,j in q) for col in zip(*a))
    assert sum(b*a[j][list(map(to_int,X)).index(resp)] for b,j in q)==lower
    return dict(cases=1,tables=len(T),feasible=len(X),matrix_entries=len(T)*len(X),
                with_break=int(bool(d["break_after"])),positive=int(lo>0),
                nontrivial_lottery=int(len(pi)>1),width_4_up=int(d["width"]>=4),
                multiple_tables=int(len(T)>1),rounds=report["rounds"])


def random_data(rng,n,h,m,gaps=True):
    splits = [j for j in range(1,n) if rng.random()<.19] if gaps else []
    allowed = cells(n,h,splits)
    blocks = rng.choices(allowed,k=m)
    c = [rng.randint(0,3) for i in range(n)]
    k = rng.choice([0,1,2,rng.randrange(n+1),n+1])
    W = rng.choice([None,0,2,4,8,rng.randint(0,sum(c))])
    return record(n,h,blocks,splits,c,k,W)


def stress_data(rng,n,h,m):
    # Adjacent doublets often create nontrivial endpoint ambiguity.
    blocks = [(j,j+1) for j in range(1,min(m,n-1)+1)]
    blocks += rng.choices(cells(n,h,[]),k=m-len(blocks))
    c = [rng.choice([0,1,1,1,2]) for i in range(n)]
    return record(n,h,blocks,[],c,rng.choice([1,1,2,3]),rng.choice([1,2,None]))


def hard_examples():
    expected = [{(2,3):F(1,6),(2,4):F(1,6),(3,4):F(1,3),(4,5):F(1,3)},
                {(1,2,4):F(1,3),(1,2,5):F(1,3),(2,5,6):F(1,3)},
                {(1,2,4):F(1,5),(2,3,4):F(1,5),(2,4,5):F(1,5),(4,5,6):F(2,5)}]
    res = []
    for d,v,lottery in zip(examples(),[F(5,6),F(2,3),F(4,5)],expected):
        r = solve(d)
        assert verify(r)==(v,v)
        assert {tuple(t["selected"]):F(t["probability"]) for t in r["selection"]}==lottery
        previous = F(0),F(6)
        for rounds in range(1,r["rounds"]+1):
            t = solve(d,rounds)
            a,b = verify(t)
            assert previous[0]<=a<=v<=b<=previous[1]
            assert t["optimal"]==(rounds==r["rounds"])
            previous = a,b
        if d["width"]==6:
            assert verify(solve(dict(d,width=1000)))==(v,v)
        scale = 2**190+3
        g = dict(d,start_mass=[scale*x for x in d["start_mass"]],
                 end_mass=[scale*x for x in d["end_mass"]])
        assert verify(solve(g))==(v*scale,v*scale)
        res.append(r)
    return res


def small_boundaries():
    out = []
    for h in (4,5,6,77):
        k = 2 if h==4 else 3
        cost = [3,1,3,1,3] if h==4 else [4,1,1,1,4]
        d = record(5,h,[(1,2),(2,4),(4,5)],[],cost,k,k)
        ins = Instance(d)
        for p in map(F,["0","1/7","1/2","3/5","1"]):
            options = [[2],[4]] if h==4 else [[],[2,4]]
            pi = [(q,to_int(x)) for q,x in zip([p,1-p],options) if q]
            actual = attack(ins,pi)[0]
            assert actual==max(p,1-p)+(0 if h==4 else p)
            assert verify(solve(d))==(0,0)
            out.append(actual)
    return len(out)


def check_reachability():
    count,ok = 0,0
    for n in range(1,5):
        for h in range(1,n+1):
            for cuts in product((0,1),repeat=n-1):
                breaks = [j+1 for j,x in enumerate(cuts) if x]
                allowed = set(cells(n,h,breaks))
                for m in range(1,4):
                    sides = [[z.count(j) for j in range(n)]
                             for z in combinations_with_replacement(range(n),m)]
                    for a,b in product(sides,repeat=2):
                        exp = bool(tables(a,b,allowed))
                        d = dict(width=h,max_items=2,costs=[1]*n,break_after=breaks,start_mass=a,end_mass=b)
                        try:
                            Instance(d)
                        except ValueError:
                            assert not exp
                        else:
                            assert exp
                            ok += 1
                        count += 1
    return dict(attempted=count,feasible=ok)


def check_allocations(rng):
    for _ in range(700):
        m = rng.randint(1,6)
        a = [rng.randint(0,3) for j in range(m)]
        b = rng.randint(0,sum(a)+1)
        caps = sorted(rng.randint(0,sum(a)+1) for j in range(m))
        exp = [z for z in product(*(range(u+1) for u in a))
               if sum(z)==b and all(sum(z[:i+1])<=c for i,c in enumerate(caps))]
        assert list(_residuals(a,b,caps))==exp
    return 700


def check_invalid():
    data = next(examples())
    bad = [dict(data,unknown=2),dict(data,max_items=True),dict(data,costs=[1.0]*6),
           dict(data,break_after=[1]),dict(data,break_after=[3,3]),dict(data,break_after=[0]),
           dict(data,width=0),dict(data,max_cost=-1),dict(data,end_mass=[0]*6),
           dict(data,start_mass=[0]*6,end_mass=[0]*6)]
    for m in bad:
        try:
            solve(m)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted invalid input")
    r = solve(data)
    tampered = []
    for path,value in [(("selection",0,"probability"),"9/10"),(("worst_case","intervals",0,2),99),
                       (("opponent",0,"rival_score"),999),(("bounds_mass",1),"1"),
                       (("optimal",),False),(("best_fixed_response",),[6,7]),
                       (("bounds_normalized",0),"0"),(("worst_case","expected_score"),"0.001")]:
        q = deepcopy(r)
        obj = q
        for key in path[:-1]:
            obj = obj[key]
        obj[path[-1]]=value
        tampered.append(q)
    for r in tampered:
        try:
            verify(r)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted modified certificate")
    return dict(bad_inputs=len(bad),modified_certificates=len(tampered))


def compare_three():
    """Optional cross-check with the separate analytic width-three implementation."""
    sys.path.insert(0,str(HERE.parent/"mixed"))
    from randomize import Endpoints,solve_mixed,game
    rng = Random(997)
    positive = 0
    for i in range(180):
        n = rng.randint(4,12)
        d = random_data(rng,n,3,9) if i%2 else stress_data(rng,n,3,11)
        law = Endpoints(d["start_mass"],d["end_mass"],[j in d["break_after"] for j in range(1,n+1)])
        small = solve_mixed(law,d["costs"],d["max_items"],d["max_cost"],max_rounds=None)
        a,b = verify(solve(d))
        assert small.closed and a==b==small.upper
        positive += int(b>0)
    print("PASS width-3 direct comparison",180,"positive",positive)
    for j in range(225):
        m,n = rng.randint(1,10),rng.randint(1,10)
        scale = [0,1,10,10**38][j%4]
        matrix = [[rng.randint(0,scale) for col in range(n)] for row in range(m)]
        p,q,v = game(matrix)
        assert (v,p,q)==equilibrium(matrix)
    print("PASS integer simplex comparison",225)


def run():
    rng = Random(20261216)
    certs = hard_examples()
    totals = Counter()
    datasets = [dict(d,break_after=[]) for d in examples()]
    for i in range(420):
        n = rng.randint(1,7)
        datasets.append(random_data(rng,n,rng.randint(1,n+2),rng.randint(1,6)))
    for i in range(180):
        n = rng.randint(3,7)
        datasets.append(stress_data(rng,n,rng.randrange(3,8),rng.randrange(3,7)))
    high = 0
    for d in datasets:
        row = audit(d,rng)
        high = max(high,row.pop("rounds"))
        totals.update(row)
    totals["max_rounds"] = high
    result = dict(seed=20261216,complete_games=dict(totals),
                  five_position_lotteries=small_boundaries(),
                  reachability=check_reachability(),allocation_checks=check_allocations(rng),
                  negative_controls=check_invalid())
    return result,certs


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write",action="store_true",help="write reference aggregates and certificates")
    ap.add_argument("--compare-three",action="store_true",help="also load ../mixed (requires NumPy and Numba)")
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError("Tests require assertions")
    results,certs = run()
    for name,obj in [("results",results),("certificates",certs)]:
        target = HERE/(name+".json")
        if args.write:
            target.write_bytes((json.dumps(obj,indent=2)+"\n").encode())
        else:
            assert json.loads(target.read_bytes())==obj
    print("PASS",json.dumps(results))
    if args.compare_three:
        compare_three()


if __name__=="__main__":
    main()
