"""Cross-check the flow LP, optimal feasible integer projection, and error bars."""
import argparse
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
from random import Random
import sys
import json
from domain import Domain,quantize,error_coefficient,error_bound
from network import instance,solve
from scale import project,discrepancy,verify_projection,scaled_recommend,large_example
from direct import direct
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"wide"))
import solve as wide


def cells_for(d):
    n = len(d["costs"])
    return [(l,r) for l in range(n) for r in range(l,min(n,l+d["width"]))
            if not set(range(l+1,r+1)).intersection(d.get("break_after",[]))]


def synthetic(rng,vary):
    n = rng.randint(1,6)
    k = rng.randint(0,min(3,n))
    d = dict(costs=[rng.randint(0,3) for _ in range(n)],width=rng.randint(1,n+1),
        max_items=k,max_cost=rng.randint(0,6),break_after=[i for i in range(1,n) if rng.random()<.15])
    a,b = [0]*n,[0]*n
    cells = cells_for(d)
    for _ in range(rng.randint(1,7)):
        l,r = rng.choice(cells)
        val = rng.randint(1,10**9) if vary else 1
        a[l] += val
        b[r] += val
    return dict(d,start_mass=a,end_mass=b)


def brute(d,M):
    s = Domain.parse(d)
    best = None
    count = 0
    for row in combinations_with_replacement(cells_for(d),M):
        x = [0]*len(s.a)
        y = x.copy()
        for a,b in row:
            x[a]+=1
            y[b]+=1
        cost = sum(abs(p*M-q*s.total) for p,q in zip(s.a+s.b,x+y))
        best = cost if best is None else min(cost,best)
        count+=1
    return F(best,M*s.total),count


def numeric(x):
    return round(float(x),10)


def audit():
    if not __debug__:
        raise RuntimeError("assertions required")
    from network import _balance
    from itertools import islice
    huge = 10**16
    assert list(islice(_balance([huge,huge],huge,0),3))==[(huge,0),(huge-1,1),(huge-2,2)]
    assert list(_balance([3,4],2,1))==[]
    assert list(_balance([3,4],5,1))==[(3,2)]
    for h,k,c in [(1,0,0),(1,1,F(1,2)),(1,3,F(1,2)),(2,3,F(3,2)),(3,3,2),(4,2,F(3,2))]:
        domain = Domain.parse(dict(start_mass=[1]*4,end_mass=[1]*4,costs=[1]*4,width=h,max_items=k))
        assert error_coefficient(domain)==c
    rng = Random(20261216)
    cases,projection = 0,0
    distinct,strict,large,combos,max_edges = 0,0,0,0,0
    errors = []
    benchmarks = {}
    for i in range(183):
        d = instance(i+4) if i<3 else synthetic(rng,False)
        result = solve(d)
        exact = wide.solve(d)
        wide.verify(exact)
        assert exact["optimal"]
        truth = F(exact["bounds_normalized"][0])
        errors.extend([abs(result["normalized_value"]-float(truth)),
                      abs(direct(d)-float(truth)),result["primal_error"],result["dual_error"]])
        max_edges = max(max_edges,result["attack_edges"])
        if i<3:
            assert truth*6==[F(5,6),F(2,3),F(4,5)][i]
            benchmarks[str(d["width"])] = {k:v for k,v in result.items()
                                           if k.endswith(("_nodes","_edges","features"))}
            benchmarks[str(d["width"])]["exact_normalized"] = str(truth)
        cases+=1
    for _ in range(175):
        d = synthetic(rng,True)
        s = Domain.parse(d)
        M = rng.randint(1,4)
        out,proof = project(d,M)
        assert out==verify_projection(d,proof)
        delta = F(proof["l1_mass_error"])
        best,count = brute(d,M)
        assert delta==best and delta<=F(len(s.a),M)
        combos+=count
        strict += int(delta<F(proof["cumulative_floor_l1"]))
        projection+=1
        if _<80:
            u = direct(d)
            v = solve(out)["normalized_value"]
            eps = F(proof["loss_error_bound"])
            assert abs(u-v)<=float(eps)+1.e-7
            sel = scaled_recommend(d,M)
            value = direct(d,sel["original_problem"]["strategy"])
            low,high = map(F,sel["original_problem"]["bounds_normalized"])
            assert float(low)-1.e-7<=u<=value+1.e-7 and value<=float(high)+1.e-7
            large+=1
            distinct+=int(value>u+1.e-7)
    assert max(errors)<1e-7
    d = large_example()
    proof = scaled_recommend(d,6)
    owner = proof["original_problem"]
    for invalid in ([],[{"selected":[1],"probability":"-1"},{"selected":[2],"probability":"2"}],
                    [{"selected":[1,1],"probability":1}],[{"selected":[7],"probability":1}]):
        try:
            direct(d,invalid)
        except ValueError:
            continue
        raise AssertionError("invalid lottery accepted")
    value = direct(d)
    actual = direct(d,owner["strategy"])
    lo,hi = map(F,owner["bounds_normalized"])
    assert float(lo)-1e-7<=value<=actual+1.e-7 and actual<=float(hi)+1.e-7
    # No rate guarantee is needed for these independent certificate checks.
    for name in ("loss_error_bound","l1_mass_error","dual_potential","rounded_witness",
                 "l1_coefficient","cumulative_floor_l1","rounds"):
        bad = proof["projection"].copy()
        bad[name] = [] if type(bad[name])==list else "123"
        try:
            verify_projection(d,bad)
        except ValueError:
            continue
        raise RuntimeError("corrupt certificate passed")
    return dict(seed=20261216,lp_solver_checks=cases,lp_max_attack_edges=max_edges,benchmark=benchmarks,
        tolerance=1e-7,all_within_tolerance=True,projection_bruteforce_cases=projection,
        small_tables=combos,better_than_cumulative_floor=strict,large_mass_approximation_checks=large,
        strictly_suboptimal_for_coarse_M=distinct,
        illustration=dict(original_instance=d,projection=proof["projection"],
            certificate=owner,independent_lp_opt=numeric(value),returned_strategy_lp_regret=numeric(actual)))


if __name__=="__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args = p.parse_args()
    results = audit()
    path = HERE/"results.json"
    if args.write:
        path.write_bytes((json.dumps(results,indent=2)+"\n").encode())
    else:
        assert results==json.loads(path.read_bytes())
    print("PASS LP/direct/exact",results["lp_solver_checks"],"projection",
          results["projection_bruteforce_cases"],"coarse",results["large_mass_approximation_checks"])
    print("explicitly suboptimal",results["strictly_suboptimal_for_coarse_M"],
          "strictly lower L1", results["better_than_cumulative_floor"])
    print("large",results["illustration"]["independent_lp_opt"],results["illustration"]["returned_strategy_lp_regret"])
