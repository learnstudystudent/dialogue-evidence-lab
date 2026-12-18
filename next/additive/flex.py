"""Post-process an empirical solution, allowing both distributions their own denominators.

A denominator or support cap can skip this candidate, never invalidate an older
bound. This verifier recomputes global responses against each reported mixture.
"""
from copy import deepcopy
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import argparse
import json
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import scheme as alg
from polish import refine
from solve import equilibrium, _mask,score


def _integer(rows,prob,cap):
    D = lcm(*(a.denominator for a in prob))
    if D>cap:
        return None
    return [dict(row,count=int(p*D)) for row,p in zip(rows,prob) if p]


def candidates(game,witness,cap):
    choices = witness["choices"]
    scenarios = witness["scenarios"]
    if max(len(choices),len(scenarios))>16:
        return {}
    n = game.ins.n
    cols = [_mask(row["selected"],n) for row in choices]
    payoff = []
    for row in scenarios:
        table = [(i-1,j-1,v) for i,j,v in row["table"]]
        b = game.ins.total + score(table,_mask(row["rival"],n))
        payoff.append([b-score(table,x) for x in cols])
    _,a,b = equilibrium(payoff)
    return {k:raw for k,p in (("choices",a),("scenarios",b))
            if (raw:=_integer(witness[k],p,cap)) is not None}


def _den(rows):
    return sum(alg._count(item["count"]) for item in rows)


def separated_gap(game,w):
    """Check a pair of arbitrary positive-count mixtures with different totals."""
    # Each bound is calculated separately. For the unused distribution put
    # all its mass on one valid row. No LCM appears in a DP dimension.
    ns,na = _den(w["choices"]),_den(w["scenarios"])
    alg.require(ns>0 and na>0,"empty distribution")
    if ns==na:
        return alg.gap(game,w,ns)
    high = alg.gap(game,dict(w,scenarios=[dict(w["scenarios"][0],count=ns)]),ns)[1]
    low = alg.gap(game,dict(w,choices=[dict(w["choices"][0],count=na)]),na)[0]
    alg.require(low<=high,"inconsistent bounds")
    return low,high


def evaluate(game,proj,w):
    lo,hi = separated_gap(game,w)
    eta = F(proj["loss_error_bound"])
    a,b = max(F(0),lo-eta),min(F(1),hi+eta)
    return dict(choice_units=_den(w["choices"]),scenario_units=_den(w["scenarios"]),
        projected_lower_raw=str(lo),projected_loss=str(hi),gap=str(hi-lo),
        original_value_bounds=list(map(str,(a,b))),returned_loss_at_most=str(b),
        additive_error_at_most=str(b-a))


def adapt(base):
    fixed = refine(base)
    N=base["L"]**2
    cap=max(16,4*N)
    game = alg.Game(alg.verify_projection(base["input"],base["projection"]))
    start = fixed["witness"]
    alt = dict(start,**candidates(game,base["witness"],cap))
    lo,hi=separated_gap(game,alt)
    w = {}
    for name,new,old in (("choices",hi,F(fixed["bounds"]["projected_loss"])),
                         ("scenarios",-lo,-F(fixed["bounds"]["projected_lower_raw"]))):
        key = new<old or (new==old and _den(alt[name])<_den(start[name]))
        w[name]=(alt if key else start)[name]
    bounds=evaluate(game,base["projection"],w)
    assert F(bounds["gap"])<=F(fixed["bounds"]["empirical_gap"])
    assert F(bounds["additive_error_at_most"])<=F(fixed["bounds"]["additive_error_at_most"])
    return dict(input=base["input"],projection=base["projection"],count_cap=cap,
                witness=deepcopy(w),bounds=bounds)


def check(report):
    alg.Instance(report["input"])
    p=report["projection"]
    game=alg.Game(alg.verify_projection(report["input"],p))
    cap=alg._count(report["count_cap"])
    w=report["witness"]
    alg.require(max(_den(w[k]) for k in ("choices","scenarios"))<=cap,"mass limit exceeded")
    out=evaluate(game,p,w)
    alg.require(report["bounds"]==out,"bounds differ from verified values")
    return out


def demo():
    # h=6, exact loss 2/15 in a problem of six units. A 144-way lottery
    # cannot make both bounds equal, because 5 does not divide 144.
    return dict(width=6,start_mass=[2,2,0,2,0,0],end_mass=[0,1,0,2,1,2],
                max_items=3,max_cost=3,costs=[1]*6)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path",nargs="?",help="a scheme.py --full report, or '-' for stdin")
    parser.add_argument("--verify",help="a report produced by flex.py --full")
    parser.add_argument("--full",action="store_true")
    args=parser.parse_args()
    def read(name):
        return json.loads(sys.stdin.buffer.read() if name=="-" else Path(name).read_bytes())
    if args.verify:
        alg.require(not args.path,"pass only --verify and a file")
        result=check(read(args.verify))
    else:
        source = alg.solve(demo(),6,12) if not args.path else read(args.path)
        improved=adapt(source)
        check(improved)
        result=improved if args.full else dict(
            raw_gap=source["bounds"]["empirical_gap"],
            fixed_grid_gap=refine(source)["bounds"]["empirical_gap"],
            final=improved["bounds"],choices=improved["witness"]["choices"])
    print(json.dumps(result,indent=2))
