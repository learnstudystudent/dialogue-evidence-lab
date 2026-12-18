"""Optional small-support reweighting with global post-checks.

Input and output are also valid scheme.py reports. The base report remains
unchanged. This routine is not needed for the worst-case accuracy theorem.
"""
from fractions import Fraction as F
import argparse
import json
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from scheme import (_mask,check,example,gap,Game,result,score,solve,verify_projection)
from solve import equilibrium


def _weights(rows,prob,N):
    whole = [int(p*N) for p in prob]
    ranking = sorted(range(len(rows)),key=lambda i:whole[i]-N*prob[i])
    for i in ranking[:N-sum(whole)]:
        whole[i]+=1
    assert sum(whole)==N
    return [dict(row,count=v) for row,v in zip(rows,whole) if v]


def refine(base):
    """Retain only globally checked improvements to the first two witnesses."""
    original = check(base)
    witness = base["witness"]
    choices,scenarios = witness["choices"],witness["scenarios"]
    # A *fixed* size limit. No call to a growing simplex in the polynomial scheme.
    if max(len(choices),len(scenarios))>16:
        return base
    game = Game(verify_projection(base["input"],base["projection"]))
    n = game.ins.n
    cols = [_mask(row["selected"],n) for row in choices]
    payoff = []
    for row in scenarios:
        table = [(i-1,j-1,v) for i,j,v in row["table"]]
        b = score(table,_mask(row["rival"],n))
        # Include a common shift, valid even for a non-optimal rival.
        payoff.append([game.ins.total+b-score(table,x) for x in cols])
    _,defense,attack = equilibrium(payoff)
    N = base["L"]**2
    alternate = dict(choices=_weights(choices,defense,N),
                     scenarios=_weights(scenarios,attack,N))
    lo,hi = gap(game,alternate,N)
    improved = dict(
        choices=(alternate if hi<F(original["projected_loss"]) else witness)["choices"],
        scenarios=(alternate if lo>F(original["projected_lower_raw"]) else witness)["scenarios"])
    after = result(game,base["projection"],improved,base["L"],base["grid"])
    for k in ("empirical_gap","projected_loss","additive_error_at_most"):
        assert F(after[k])<=F(original[k])
    assert F(after["projected_lower_raw"])>=F(original["projected_lower_raw"])
    return dict(base,witness=improved,bounds=after)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path",nargs="?",help="a scheme.py --full report, or '-' for stdin")
    parser.add_argument("--full",action="store_true")
    args=parser.parse_args()
    source = solve(example(),6,12) if not args.path else json.loads(
        sys.stdin.buffer.read() if args.path=="-" else Path(args.path).read_bytes())
    updated = refine(source)
    check(updated)
    report = updated if args.full else dict(initial=source["bounds"],final=updated["bounds"],
                                             choices=updated["witness"]["choices"])
    print(json.dumps(report,indent=2))
