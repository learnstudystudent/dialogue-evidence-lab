"""Compare a fixed decision to a private lottery on the same input as select_evidence.py."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys
from randomize import Endpoints, solve_mixed, HERE, objective
sys.path.insert(0,str(HERE.parent))
from select_evidence import recommend, ids, intervals, mask


def compare(data,repair=False,max_nodes=500,max_rounds=100):
    fixed = recommend(data,repair,max_nodes)
    law = Endpoints(fixed["fitted_start"],fixed["fitted_end"],
                    mask(data.get("break_after",[]),len(fixed["fitted_start"])))
    solution = solve_mixed(law,data["costs"],data["max_items"],data["max_cost"],max_rounds)
    def pack(dist):
        return [dict(probability=str(p),selected=ids(x)) for p,x in dist]
    w = law.witness(solution.rival)
    exp = sum(p*objective(w,x) for p,x in solution.selection)
    assert solution.upper==objective(w,solution.rival)-exp
    return dict(index_origin=1, mass=law.total, fraction_retained=fixed["fraction_retained"],
        information="adversary sees probabilities but not the realized selection",
        fitted_start=fixed["fitted_start"],fitted_end=fixed["fitted_end"],
        fixed=dict(selected=fixed["selected"],optimal=fixed["minimax_proved"],
                   normalized_regret=str(Fraction(fixed["worst_regret"],law.total))),
        lottery=pack(solution.selection),optimal=solution.closed,rounds=solution.rounds,
        normalized_regret_bounds=[str(v/law.total) for v in (solution.lower,solution.upper)],
        worst_expected_regret=str(solution.upper/law.total),
        worst_case=dict(rival=ids(solution.rival),expected_score=str(exp),
                        rival_score=objective(w,solution.rival),compatible_intervals=intervals(w)),
        dual_lottery=pack(solution.opponent),best_fixed_response=ids(solution.response),
        midpoint_lower_bound=str(Fraction(solution.midpoint_regret,2*law.total)))


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path",nargs="?",default=str(HERE.parent/"example.json"))
    parser.add_argument("--repair",action="store_true")
    parser.add_argument("--max-nodes",type=int,default=500)
    parser.add_argument("--max-rounds",type=int,default=100)
    args = parser.parse_args()
    try:
        raw = sys.stdin.buffer.read() if args.path=="-" else Path(args.path).read_bytes()
        print(json.dumps(compare(json.loads(raw),args.repair,args.max_nodes,args.max_rounds),indent=2))
    except (ValueError,TypeError,OverflowError,OSError) as err:
        parser.error(str(err))
