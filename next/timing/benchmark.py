"""Offline single-thread synthetic benchmark, with independent LP certificates."""
from __future__ import annotations
import os
import sys
from pathlib import Path
from collections import defaultdict
from dataclasses import dataclass
from itertools import product
from hashlib import sha256
from time import perf_counter_ns, process_time_ns
import argparse
import json
import platform
import warnings

sys.dont_write_bytecode = True
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMBA_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
import scipy
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import csc_matrix
import numba
import threadpoolctl
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent/"robust"))
from endpoints import Endpoints

SEED = 20261216
SIZES = [32, 64, 128, 160, 256, 512]
BASE = (10, 130)
EXTRA = [(5,130), (20,130), (10,65), (10,260), (10,None)]
CASES = 7
ROUNDS = 9
TOL = 1e-7
TIMER = perf_counter_ns

# SciPy forwards this HiGHS parameter. Suppress only the forwarding notice.
warnings.filterwarnings("ignore", message=r"Unrecognized options detected: .*'threads'.*",
                        category=OptimizeWarning)


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def timed(fn, *args):
    t0 = TIMER()
    output = fn(*args)
    return TIMER()-t0, output


def summary(ns):
    p50,p90 = np.quantile(np.asarray(ns)/1e3, [.5,.9])
    return {"count": len(ns), "p50_us": round(float(p50),1), "p90_us": round(float(p90),1)}


def digest(path):
    return sha256(path.read_bytes().replace(b"\r\n",b"\n")).hexdigest()


@dataclass
class Case:
    n: int
    gap: np.ndarray
    start: np.ndarray
    end: np.ndarray
    costs: np.ndarray
    x: np.ndarray
    y: np.ndarray
    rhs: np.ndarray
    k: int
    cap: int|None

    def model(self):
        return Endpoints(self.start, self.end, self.gap)


def problem(n, serial, k=10, cap=130, small=False):
    rng = np.random.default_rng([SEED,n,serial,int(small)])
    s,e = np.zeros((2,n),dtype=np.int64)
    gap = np.zeros(n,dtype=bool)
    if small and serial:
        gap[n//2-1] = True
    for i in range(n):
        for j in range(i,min(n,i+3)):
            if any(gap[i:j]):
                break
            value = int(rng.integers(0,100))
            s[i] += value
            e[j] += value
    c = rng.integers(1,43,size=n,dtype=np.int64)
    if small and serial==2:
        c[0] = 0
    def choose():
        mask = np.zeros(n,dtype=bool)
        used = count = 0
        for i in rng.permutation(n):
            if count<k and (cap is None or used+c[i]<=cap):
                mask[i] = True
                count += 1
                used += c[i]
        return mask
    return Case(n,gap,s,e,c,choose(),choose(),np.r_[s,e].astype(float),k,cap)


class LP:
    """Band-restricted transportation table. Reuse only A_eq, never a basis."""
    def __init__(self,n,gap):
        l,r = zip(*((i,j) for i in range(n) for j in range(i,min(i+3,n))
                    if not any(gap[i:j])))
        self.l = np.asarray(l)
        self.r = np.asarray(r)
        m = len(l)
        ci = np.arange(m)
        self.a = csc_matrix((np.ones(2*m),(np.r_[self.l,n+self.r],np.r_[ci,ci])),
                            shape=(2*n,m))

    def score(self,mask):
        # Number of unselected positions in each closed interval.
        missing = np.r_[0,np.cumsum(~mask)]
        return (missing[self.r+1]==missing[self.l]).astype(float)

    def solve(self,weights,rhs):
        ans = linprog(weights,A_eq=self.a,b_eq=rhs,bounds=(0,None),
                      method="highs",options={"threads":1,"presolve":True})
        check(ans.success, f"unexpected LP status {ans.status}")
        return ans.fun,ans.x

    def bounds(self,x,y,rhs):
        coeff = self.score(x)-self.score(y)
        low,lw = self.solve(coeff,rhs)
        neg,hw = self.solve(-coeff,rhs)
        return (low,-neg),lw,hw


def both(law,x,y):
    return law.bounds(x,y),law.witness(y,x),law.witness(x,y)


class Audit:
    def __init__(self):
        self.tally = defaultdict(int)
        self.error = defaultdict(float)

    def record(self,field,error):
        error = float(error)
        self.error[field] = max(self.error[field],error)
        check(np.isfinite(error) and error<=TOL, f"{field}, error {error}")

    def witness(self,t,lp,w,x,y,expected,key):
        # No use of the production objective or the LP objective builder.
        if w.ndim==2:
            vals = w[lp.r,lp.r-lp.l]
            check(w.shape==(t.n,3) and np.all(w>=0) and w.sum()==vals.sum(),"illegal support")
        else:
            vals = w
        self.record("negative_mass", max(0,-min(vals)))
        a = np.bincount(lp.l,weights=vals,minlength=t.n)
        b = np.bincount(lp.r,weights=vals,minlength=t.n)
        self.record("endpoint",max(np.max(abs(a-t.start)),np.max(abs(b-t.end))))
        score = sum(float(m)*(int(all(x[i:j+1]))-int(all(y[i:j+1])))
                    for i,j,m in zip(lp.l,lp.r,vals) if m)
        self.record("witness_score",abs(score-expected))
        self.tally[key] += 1

    def pair(self,t,lp,raw,full,opt):
        check(raw==full[0], "closed-form bounds disagree")
        for i in range(2):
            self.record("lp_bound",abs(raw[i]-opt[0][i]))
            self.witness(t,lp,full[i+1],t.x,t.y,raw[i],"closed_witnesses")
            self.witness(t,lp,opt[i+1],t.x,t.y,raw[i],"lp_witnesses")
        self.tally["paired_cases"] += 1
        self.tally["nonpoint_ranges"] += int(raw[0]!=raw[1])

    def rival(self,t,lp,cert,also_lp=True):
        y = cert.rival
        check(cert.regret>=0 and y.sum()<=t.k and
              (t.cap is None or t.costs[y].sum()<=t.cap),"rival infeasible")
        self.witness(t,lp,cert.witness,y,t.x,cert.regret,"dp_witnesses")
        if also_lp:
            # The returned rival's gap is optimal over compatible tables.
            # This is not a claim of an exhaustive search over all large rivals.
            neg,w = lp.solve(lp.score(t.x)-lp.score(y),t.rhs)
            self.record("returned_rival_lp",abs(cert.regret+neg))
            self.witness(t,lp,w,y,t.x,cert.regret,"rival_lp_witnesses")


def exhaustive(audit):
    for n in range(5,9):
        for serial in range(3):
            t = problem(n,serial,3,50,True)
            lp = LP(n,t.gap)
            cert = t.model().regret(t.x,t.costs,t.k,t.cap)
            audit.rival(t,lp,cert,False)
            best = float("-inf")
            for items in product([False,True],repeat=n):
                y = np.asarray(items)
                if sum(items)>t.k or t.costs[y].sum()>t.cap:
                    continue
                neg,w = lp.solve(lp.score(t.x)-lp.score(y),t.rhs)
                audit.witness(t,lp,w,y,t.x,-neg,"exhaustive_lp_witnesses")
                best = max(best,-neg)
            audit.record("exhaustive_regret",abs(best-cert.regret))
            audit.tally["exhaustive_cases"] += 1


def cold():
    t = problem(128,0)
    times = {}
    times["model_init"],law = timed(t.model)
    times["lp_matrix"],lp = timed(LP,t.n,t.gap)
    times["bounds"],_ = timed(law.bounds,t.x,t.y)
    times["bounds_both_witnesses"],_ = timed(both,law,t.x,t.y)
    times["lp_both"],_ = timed(lp.bounds,t.x,t.y,t.rhs)
    times["regret_including_jit"],_ = timed(law.regret,t.x,t.costs,t.k,t.cap)
    return {k:round(v/1e3,1) for k,v in times.items()}


def trial(n,k,b,rng,audit):
    cases = [problem(n,j,k,b) for j in range(CASES)]
    pair = (k,b)==BASE
    lp = LP(n,cases[0].gap)
    models = [t.model() for t in cases]
    samples = defaultdict(list)
    # One unmeasured warm-up per distinct case. Validation stays outside timing.
    for t,law in zip(cases,models):
        if pair:
            audit.pair(t,lp,law.bounds(t.x,t.y),both(law,t.x,t.y),lp.bounds(t.x,t.y,t.rhs))
        audit.rival(t,lp,law.regret(t.x,t.costs,k,b))
    for _ in range(ROUNDS):
        for j in rng.permutation(CASES):
            t,law = cases[j],models[j]
            jobs = {"regret": (law.regret,t.x,t.costs,k,b)}
            if pair:
                jobs.update(model_init=(t.model,),lp_matrix=(LP,n,t.gap),
                            bounds=(law.bounds,t.x,t.y),
                            bounds_both_witnesses=(both,law,t.x,t.y),
                            lp_both=(lp.bounds,t.x,t.y,t.rhs))
            keys = list(jobs)
            rng.shuffle(keys)
            out = {}
            for name in keys:
                dt,out[name] = timed(*jobs[name])
                samples[name].append(dt)
            if pair:
                audit.pair(t,lp,out["bounds"],out["bounds_both_witnesses"],out["lp_both"])
            audit.rival(t,lp,out["regret"],False)
    return dict(n=n,k=k,cap=b,
                unique_cases=CASES,replicates=ROUNDS,
                active_cost_limits=sum(int(b is not None and np.sort(t.costs)[-k:].sum()>b)
                                       for t in cases),
                times={key:summary(ns) for key,ns in sorted(samples.items())})


def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true",help="replace the local aggregate timing record")
    parser.add_argument("--check",action="store_true",help="compare only deterministic numerical checks")
    args = parser.parse_args()
    if args.write and args.check:
        parser.error("select at most one mode")
    rng = np.random.default_rng(SEED)
    audit = Audit()
    numba.set_num_threads(1)
    with threadpoolctl.threadpool_limits(limits=1):
        first = cold()
        pools = [{key:p[key] for key in ("internal_api","num_threads","version")}
                 for p in threadpoolctl.threadpool_info()]
        check(all(p["num_threads"]==1 for p in pools),"unexpected thread count")
        exhaustive(audit)
        order = [(n,*BASE) for n in SIZES]+[(128,k,b) for k,b in EXTRA]
        rng.shuffle(order)
        before,pcpu = TIMER(),process_time_ns()
        results = [trial(*args_,rng,audit) for args_ in order]
        wall,used = TIMER()-before,process_time_ns()-pcpu
    ordered = sorted(results,key=lambda row:(row["n"],row["k"],
                                             row["cap"] if row["cap"] is not None else 10**9))
    check(audit.tally["paired_cases"]==len(SIZES)*CASES*(ROUNDS+1),"pair count")
    record = {
        "environment": {"os":platform.system(),"machine":platform.machine(),
                        "python":platform.python_version(),"numpy":np.__version__,
                        "scipy":scipy.__version__,"numba":numba.__version__,
                        "threadpoolctl":threadpoolctl.__version__,"threadpools":pools,
                        "numba_threads":numba.get_num_threads(),"highs_threads_requested":1},
        "input_sha256_lf": {p.name:digest(p) for p in
            [Path(__file__),ROOT/"PROTOCOL.md",ROOT.parent/"robust/endpoints.py",
             ROOT.parent/"decision/packing.py"]},
        "seed":SEED,"first_call_us":first,
        "measurement_loop_wall_ms":round(wall/1e6,1),
        "measurement_loop_process_ms":round(used/1e6,1),
        "timings":ordered,"checks":dict(audit.tally),"max_abs_errors":dict(audit.error),
        "tolerance":TOL}
    path = ROOT/"results.json"
    if args.write:
        path.write_bytes((json.dumps(record,indent=2)+"\n").encode("utf-8"))
    if args.check:
        saved = json.loads(path.read_text(encoding="utf-8"))
        check(saved["checks"]==record["checks"],"audit counts differ")
        check(saved["input_sha256_lf"]==record["input_sha256_lf"],"source digests changed")
        check(max(saved["max_abs_errors"].values())<=TOL,"saved numerical check exceeds tolerance")
    print("PASS",record["checks"],record["max_abs_errors"])
    for t in ordered:
        print(t["n"],t["k"],t["cap"],{name:(a["p50_us"],a["p90_us"]) for name,a in t["times"].items()})


if __name__=="__main__":
    main()
