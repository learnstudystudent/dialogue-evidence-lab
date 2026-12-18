"""Offline regression and independent comparison for the additive algorithm."""
from __future__ import annotations
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path
import argparse
import json
from random import Random
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import scheme as alg
import solve as exact
from polish import refine


def problem(rng,huge):
    n = rng.randint(1,8)
    k = rng.randint(0,n+1)
    h = rng.randint(1,n+1)
    # A binary cap large enough to make an array indexed by money unworkable.
    unit = 2**rng.randint(70,160)
    c = [rng.randint(0,7)*unit+rng.randint(0,8) for _ in range(n)]
    cap = rng.randint(0,4*k)*unit+rng.randint(0,7)
    gaps = [r for r in range(1,n) if rng.randrange(8)==0]
    cells = [(i,j) for i in range(n) for j in range(i,min(i+h,n))
              if not any(i<r<=j for r in gaps)]
    a,b = [0]*n,[0]*n
    for t in range(rng.randint(1,7)):
        i,j = rng.choice(cells)
        value = rng.randint(1,10**24) if huge else 1
        a[i]+=value
        b[j]+=value
    return dict(costs=c,max_cost=cap,max_items=k,break_after=gaps,width=h,start_mass=a,end_mass=b)


def lottery(report):
    N = report["bounds"]["iterations"]
    return [(F(x["count"],N),x["selected"]) for x in report["witness"]["choices"]]


def domains(report):
    ins = exact.Instance(alg.verify_projection(report["input"],report["projection"]))
    pi = [(p,exact._mask(x,ins.n)) for p,x in lottery(report)]
    high,_ = exact.attack(ins,pi)
    actual = exact.solve(ins,warm=True)
    exact.verify(actual)
    assert actual["optimal"]
    lo,hi = map(F,actual["bounds_normalized"])
    b = report["bounds"]
    assert F(b["projected_lower_raw"])<=lo==hi<=high/ins.total==F(b["projected_loss"])


def numeric(problems,report):
    from direct import direct
    count = 0
    values = {}
    for i,a in enumerate(problems+[report]):
        d = a["input"]
        fixed = [dict(selected=x,probability=str(p)) for p,x in lottery(a)]
        r = direct(d,fixed)
        opt = direct(d)
        lo,hi = map(F,a["bounds"]["original_value_bounds"])
        assert float(lo)-1.e-7<=opt<=r+1.e-7 and r<=float(hi)+1.e-7
        count+=1
        if i==len(problems):
            values = dict(example_optimum=round(opt,10),example_loss=round(r,10))
    print("PASS original-domain transportation-dual LP",count,values,flush=True)


def assert_rejections(report):
    mutations = [
        (("projection","l1_coefficient"),"8"), (("projection","dual_potential"),[]),
        (("bounds","projected_loss"),"0"), (("bounds","additive_error_at_most"),"0"),
        (("L",),1), (("grid",),False),
        (("witness","choices",0,"count"),-1),
        (("witness","choices",0,"selected"),[1,2,3,4]),
        (("witness","choices",0,"selected"),[2,2]),
        (("witness","scenarios",0,"table",0,2),17),
        (("witness","scenarios",0,"rival"),[True,2]),
        (("witness","scenarios",0,"count"),0)]
    for path,value in mutations:
        trial = deepcopy(report)
        p = trial
        for k in path[:-1]:
            p = p[k]
        p[path[-1]]=value
        try:
            alg.check(trial)
        except ValueError:
            continue
        raise AssertionError(path)
    return len(mutations)


def tests(with_lp,write):
    rng = Random(142312)
    example = alg.example()
    base = alg.solve(example,6,12)
    fixed = refine(base)
    assert alg.check(fixed)["empirical_gap"]=="0"
    assert fixed["bounds"]["additive_error_at_most"]=="67/225012"
    assert F(fixed["bounds"]["projected_loss"])==F(1,9)
    assert_rejections(fixed)
    for tol in ("1","1/2","1/10","1/1000000000000"):
        assert F(alg.plan(example,tol)["error_bound"])<=F(tol)
    rows = []
    improved = closed = raw_negative = labelled = 0
    for i in range(125):
        big = i%3==0
        p = problem(rng,big)
        T = sum(p["start_mass"])
        M = T if (not big and i%2==0) else rng.randint(1,7)
        a = alg.solve(p,M,rng.randint(1,5),rng.randint(1,21))
        before = alg.check(a)
        b = refine(a)
        after = alg.check(b)
        assert F(after["empirical_gap"])<=F(before["empirical_gap"])
        improved += F(after["empirical_gap"])<F(before["empirical_gap"])
        closed += after["empirical_gap"]=="0"
        raw_negative += F(before["projected_lower_raw"])<0
        domains(a)
        domains(b)
        if big:
            rows.append(b)
        else:
            ins = exact.Instance(p)
            v = exact.solve(ins,warm=True)
            assert v["optimal"]
            opt = F(v["bounds_normalized"][0])
            hi,_ = exact.attack(ins,[(w,exact._mask(x,ins.n)) for w,x in lottery(b)])
            low,high = map(F,after["original_value_bounds"])
            assert low<=opt<=hi/ins.total<=high
            labelled += 1
    # A stress family with all choices of exactly k locations at distinct costs.
    # The compact profit length does not grow when costs are multiplied.
    n = 44
    original = dict(width=4,max_items=14,start_mass=[1]*n,end_mass=[1]*n,
                    costs=[(1<<i) for i in range(n)],max_cost=1<<(n-2))
    stretched = dict(original,costs=[c*(10**50) for c in original["costs"]],
                     max_cost=original["max_cost"]*(10**50))
    def stress(p):
        g = alg.Game(p)
        d,e = alg.train(g,5,16)
        val = alg.gap(g,alg.distributions(g,d,e),25)
        return d,e,val,g.peak_states
    d,e,val,size = stress(original)
    assert stress(stretched)==(d,e,val,size)
    assert val==(F(0),F(0))
    stats = dict(seed=142312,cases=125,original_rational_checks=labelled,
                 very_large_scores=len(rows),improved_on_reweighting=improved,
                 projected_gap_zero_after=closed,negative_raw_lower_bounds=raw_negative,
                 rejected_mutations=assert_rejections(fixed),
                 stress=dict(n=n,K=14,largest_cost_bits=max(stretched["costs"]).bit_length(),
                             max_pareto_entries=size,spend_scaling="10^50",common_loss="0"))
    for name,o in (("base",base),("refined",fixed),("results",stats)):
        path=HERE/(name+".json")
        if write:
            path.write_bytes((json.dumps(o,indent=2)+"\n").encode())
        else:
            assert o==json.loads(path.read_bytes())
    print("PASS",stats,flush=True)
    if with_lp:
        numeric(rows,fixed)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--lp",action="store_true",help="check original losses against real LPs")
    parser.add_argument("--write",action="store_true")
    args = parser.parse_args()
    tests(args.lp,args.write)
