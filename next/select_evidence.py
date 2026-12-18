"""Standalone endpoint selection API. All JSON positions use 1-based indices.
Run python -B select_evidence.py [path.json] [--repair] [--max-nodes N].
An omitted path loads the bundled example. '-' reads standard input.
"""
from pathlib import Path
import argparse
import json
import sys
import numpy as np

ROOT = Path(__file__).resolve().parent
sys.path[:0] = [str(ROOT/"minimax"),str(ROOT/"direct")]
from minimax import Endpoints, minimize
from repair import reconcile
from endpoints import isolated
from packing import objective


def mask(positions,n):
    items = list(positions)
    if any(type(i) is not int or not 1<=i<=n for i in items) or len(set(items))!=len(items):
        raise ValueError("positions must be distinct integers in 1..n")
    result = np.zeros(n,dtype=bool)
    for i in items:
        result[i-1] = True
    return result


def ids(x):
    return (np.flatnonzero(x)+1).tolist()


def intervals(table):
    return [dict(first=int(i-j+1),last=int(i+1),mass=int(table[i,j]))
            for i,j in zip(*np.nonzero(table))]


def recommend(record,repair=False,max_nodes=None):
    """Select a single feasible set; include the worst joint law and a rival."""
    if not __debug__:
        raise RuntimeError("run without -O")
    needed = {"start_mass","end_mass","costs","max_items","max_cost"}
    allowed = needed|{"break_after","compare_selection"}
    if not isinstance(record,dict) or not needed<=record.keys() or not record.keys()<=allowed:
        raise ValueError("see example.json for required and optional keys")
    s,e,c = [record[k] for k in ("start_mass","end_mass","costs")]
    n = len(s)
    if not n or len(e)!=n or len(c)!=n or any(type(a) is not int or a<0 for v in (s,e,c) for a in v):
        raise ValueError("all three vectors must be equally long nonnegative integers")
    k,b = record["max_items"],record["max_cost"]
    if type(k) is not int or type(b) is not int or k<0 or b<0:
        raise ValueError("budgets must be nonnegative integers")
    gaps = mask(record.get("break_after",[]),n)
    raw = sum(s)+sum(e)
    if repair:
        s,e,_ = reconcile(s,e,gaps)
    model = Endpoints(s,e,gaps)
    if not model.total:
        raise ValueError("no matched mass: abstain or supply new scores")
    result = minimize(model,c,k,b,max_nodes=max_nodes)
    x = result.selected
    proof = model.regret(x,c,k,b)
    w,y = proof.witness,proof.rival
    assert result.optimum==proof.regret
    answer = dict(index_origin=1,model="one contiguous interval, length 1..3",
        fitted_start=model.s.tolist(),fitted_end=model.e.tolist(),mass=model.total,
        fraction_retained=round(2*model.total/raw,10),selected=ids(x),
        cost=int(np.asarray(c)[x].sum()),worst_regret=proof.regret,
        normalized_regret=round(proof.regret/model.total,10),
        score_range=list(model.bounds(x)),minimax_proved=result.closed,
        minimax_range=[result.lower,result.optimum],nodes=result.nodes,
        maximin_selection=ids(result.maximin),midpoint_selection=ids(result.midpoint),
        worst_case=dict(rival=ids(y),selected_score=objective(w,x),rival_score=objective(w,y),
                        compatible_intervals=intervals(w)))
    if "compare_selection" in record:
        z = mask(record["compare_selection"],n)
        comp = model.regret(z,c,k,b)
        answer["comparison"] = dict(other=ids(z),other_worst_regret=comp.regret,
            selected_minus_other=list(model.bounds(x,z)))
    return answer


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("path",nargs="?",default=str(ROOT/"example.json"))
    p.add_argument("--repair",action="store_true",help="reconcile incompatible predicted margins first")
    p.add_argument("--max-nodes",type=int,default=None,help="optional search cap; inspect minimax_proved")
    args = p.parse_args()
    try:
        source = sys.stdin.buffer.read() if args.path=="-" else Path(args.path).read_bytes()
        print(json.dumps(recommend(json.loads(source),repair=args.repair,max_nodes=args.max_nodes),indent=2))
    except (ValueError,TypeError,OverflowError,OSError) as error:
        p.error(str(error))
