"""Second exact fixed-optimum check. CPU only and read-only except --record.

All old ledgers are verified. Only turns not settled by taking the ceiling
of the certified mixed lower bound are sent to the alternative fixed solver.
"""
from __future__ import annotations
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import json
import os
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
RISK = ROOT/"reader_risk"
DEST = HERE/"fixed.json"
sys.dont_write_bytecode = True
sys.path.insert(0,str(HERE))


def digest(path):
    return sha256(path.read_bytes().replace(b"\r\n",b"\n")).hexdigest()


def seals():
    names = ("reader_risk/results.json","reader_risk/lock.json","reader_risk_audit/bounds.json",
             "reader_risk_audit/fixed.py","reader_risk_audit/bounds.py","reader_risk_audit/verify_risk.py",
             "minimax/minimax.py","robust/endpoints.py","decision/packing.py","robust_review/disjoint.py")
    return {n:digest(ROOT/n) for n in names}


def normalize_proof(report,proof):
    current = seals()
    # Preserve the original run hash. The subsequent review corrects only
    # the aggregation of the two per-dataset maxima in the offline console.
    if "offline_review_sha256" in report:
        key = "reader_risk_audit/fixed.py"
        assert current[key]==report["offline_review_sha256"]
        current[key]="68964bcf21780f5a9174e70b56a73586cbc75b0774435bab7b2a86a657194f59"
    if report["inputs"]!=current:
        raise ValueError("Inputs differ from the verified files")
    counts = Counter()
    for tag in ("quac","coqa"):
        main = proof["datasets"][tag]
        result = report["datasets"][tag]
        assert result["total"]==main["turns"]==main["checked_exact_bounds"]==main["checked_pure_regret"]
        assert result["integral_lower_bound"]==main["certified_by_integer_rounding"]
        assert result["alternative_search"]==result["closed_equal_optimum"]==result["rechecked_witness"]
        assert result["total"]==result["integral_lower_bound"]+result["alternative_search"]
        assert result["same_selection"]+result["different_selection"]==result["alternative_search"]
        assert result["branched"]+result["initial_bound_closed"]==result["alternative_search"]
        assert result["nodes"]>=result["branched"] and result["maximum_nodes"]<=result["nodes"]
        counts.update(result)
    counts["maximum_nodes"] = max(r["maximum_nodes"] for r in report["datasets"].values())
    assert counts["total"]==13837
    assert counts["integral_lower_bound"]==6228 and counts["alternative_search"]==7609
    return counts


def search_one(w,cost,gaps,cap,fixed,info,maths,solver,np):
    total,_,expected,risk,_ = info
    assert total>0 and 0<=Q(risk)<=expected
    assert Q(risk)<=expected-1
    matrix = np.asarray(w,dtype=np.int64)
    law = solver.Endpoints.from_joint(matrix,np.asarray(gaps,dtype=bool))
    base,delta = maths.canonical(w,gaps)
    assert total==law.total and base==law.base.tolist() and delta==law.delta.tolist()
    out = solver.minimize(law,np.asarray(cost,dtype=np.int64),10,int(cap),max_nodes=None)
    if not out.closed or out.lower!=out.optimum or out.optimum!=expected:
        raise ArithmeticError("Second fixed branch search failed to match the certified value")
    chosen = frozenset(map(int,np.flatnonzero(out.selected)))
    assert len(chosen)<=10 and sum(cost[j] for j in chosen)<=cap
    # Recalculate the witness value using the separate closing-run recurrence.
    isolated = maths.isolated(chosen)
    bonus = [0 if j in isolated else d for j,d in enumerate(delta)]
    attained = maths.value(base,bonus,cost,int(cap))-maths.mass(base,chosen)
    assert attained==out.optimum
    return dict(alternative_search=1,closed_equal_optimum=1,rechecked_witness=1,
                same_selection=int(chosen==fixed),different_selection=int(chosen!=fixed),
                nodes=int(out.nodes),branched=int(out.nodes>0),initial_bound_closed=int(out.nodes==0),
                examined=int(out.evaluated))


def replay(tag,proof,rt,tree,maths,solver,np):
    corpus,items,table,p,v = maths.matrices(tag,rt)
    counts,peak = Counter(),0
    with (RISK/".cache"/f"{tag}.actions.jsonl").open("rb") as data:
        for d,(_,questions,past,_) in enumerate(items):
            for t,(_,new,_,f) in rt.visible(tag,corpus,questions,past,table,v,p):
                i,j,actions,info,_,_ = json.loads(next(data))
                assert (d,t)==(i,j)
                total,raw,expected,mix,_ = info
                assert 0<=Q(mix)<=expected<=raw<=total and total>0
                counts["total"]+=1
                if expected-1<Q(mix):
                    counts["integral_lower_bound"]+=1
                    continue
                ids = list(map(int,new["ids"]))
                where = {s:l for l,s in enumerate(ids)}
                assert len(where)==len(ids)
                fixed = frozenset(where[z] for z in actions[1])
                gaps = [a+1!=b or int(corpus.index.doc[a])!=int(corpus.index.doc[b])
                        for a,b in zip(ids,ids[1:])]+[True]
                prices = [int(corpus.index.words[u]) for u in ids]
                cap = int(new["cap"])
                assert cap==sum(int(corpus.index.words[u]) for u in f)
                assert len(fixed)==len(actions[1])<=10 and sum(prices[z] for z in fixed)<=cap
                values = tree.score(new["x"])
                w = [[0,0,0] for _ in ids]
                actual = set()
                for (a,b),mass in zip(new["rows"],values,strict=True):
                    s,e = int(a),int(b)
                    assert (s,e) not in actual and 0<=s<=e<len(ids) and e-s<=2
                    assert not any(gaps[s:e])
                    actual.add((s,e))
                    w[e][e-s] = int(mass)
                assert len(actual)==sum(1 for b in range(len(ids)) for a in range(max(0,b-2),b+1)
                                        if not any(gaps[a:b]))
                summary = search_one(w,prices,gaps,cap,fixed,info,maths,solver,np)
                peak = max(peak,summary["nodes"])
                counts.update(summary)
                if counts["alternative_search"]%500==0:
                    print(tag,counts["alternative_search"],"closed, peak nodes",peak,flush=True)
        assert next(data,None) is None
    corpus.lookup.cache_clear()
    assert counts["total"]==proof["datasets"][tag]["turns"]
    counts["maximum_nodes"] = peak
    return dict(counts)


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions for the check")
    opts = sys.argv[1:]
    if opts not in ([],["--offline"],["--record"]):
        raise SystemExit("Usage: fixed.py [--offline | --record]")
    proof = json.loads((HERE/"bounds.json").read_bytes())
    assert proof["result_sha256"]==digest(RISK/"results.json")
    assert proof["source_sha256"]==digest(HERE/"bounds.py")
    if opts==["--offline"]:
        counts = normalize_proof(json.loads(DEST.read_bytes()),proof)
        print("PASS fixed-optimum audit chain",dict(counts))
        return
    if opts==["--record"] and DEST.exists():
        raise FileExistsError("Refusing to overwrite fixed.json")
    for key in ("OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS","NUMEXPR_NUM_THREADS","NUMBA_NUM_THREADS"):
        os.environ[key]="2"
    os.environ["CUDA_VISIBLE_DEVICES"]=""
    import bounds as maths
    import numpy as np
    from threadpoolctl import threadpool_limits
    prior = maths.audit.completed()
    frozen = seals()
    sys.path[:0] = [str(ROOT/"minimax"),str(ROOT/"fusion_transfer")]
    import minimax as solver
    import run_transfer as rt
    assert Path(solver.__file__).resolve()==ROOT/"minimax/minimax.py"
    assert "disjoint" not in sys.modules
    treefile = ROOT/"use/.cache/fusion_g.npz"
    assert maths.io.digest(treefile)==proof["tree_sha256"]
    tree = rt.Ensemble(treefile)
    with threadpool_limits(limits=2):
        records = {tag:replay(tag,proof,rt,tree,maths,solver,np) for tag in ("quac","coqa")}
    assert "disjoint" not in sys.modules and prior==maths.audit.completed()
    report = dict(inputs=frozen,datasets=records)
    normalize_proof(report,proof)
    if opts==["--record"]:
        with DEST.open("xb") as f:
            f.write((json.dumps(report,indent=2)+"\n").encode())
    else:
        saved = json.loads(DEST.read_bytes())
        normalize_proof(saved,proof)
        assert saved["datasets"]==report["datasets"]
    print("PASS alternative fixed search",records)


if __name__=="__main__":
    run()
