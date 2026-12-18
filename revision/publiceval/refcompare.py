"""Post hoc training-only reliability controls. Evaluate every held-out user position."""
from fractions import Fraction
from math import inf
from pathlib import Path
import json
import argparse
from hashlib import sha256
import numpy as np
from .referral_score import HERE,BASE,ROOT,OUT,VIEWS,load,maximum,trial,interval,order,require,safe

NEW=ROOT/"experiments"/"refconfidence"
METHODS=("prefix","logistic","learned")


def prepare(split):
    raw=load(split)[0]["prefix"]
    out=dict(prefix=raw)
    with np.load(NEW/(split+".npz"),allow_pickle=False) as new, np.load(
        BASE/(split+".npz"),allow_pickle=False) as old:
        for key in ("dialogue_id","turn"):
            require(np.array_equal(old[key],new[key]),"ID mismatch")
        for method in METHODS[1:]:
            score=new[method]
            require(score.shape==old["prefix_confidence"].shape and
                    np.isfinite(score).all() and (score>=0).all() and (score<=1).all(),"bad score")
            table=out[method]={}
            pos=0
            for key,cols in raw.items():
                table[key]=[(y,p,score[pos:pos+len(y),j].tolist()) for j,(y,p,s) in enumerate(cols)]
                pos+=len(cols[0][0])
            require(len(score)==pos,"row count changed")
    return out


def result():
    cal=prepare("dev")
    test=prepare("test")
    report={}
    for m in METHODS:
        cuts={}
        z=report[m]={}
        for name,k in VIEWS.items():
            by={}
            q=-inf
            for flag in (True,False):
                vals=sorted(maximum(cols,k) for cols in cal[m].values() if any(any(y) for y,p,s in cols)==flag)
                rank=order(len(vals),Fraction(1,10),Fraction(1,360))  # 3 scores x 3 windows x 2 groups
                val=vals[rank-1] if rank<=len(vals) else inf
                by["active" if flag else "other"]=dict(n=len(vals),rank=rank,q=safe(val))
                q=max(q,val)
            cuts[name]=q
            z[name]=dict(threshold=safe(q),calibration=by)
        for name,k in VIEWS.items():
            row=z[name]
            traces={}
            for policy,q,stop in (("all_low",cuts["history"],False),("stop",cuts["history"],True),
                                  ("window",cuts[name],True)):
                row[policy],traces[policy]=trial(test[m],q,k,stop)
            require(all(traces["stop"][d][1]==traces["all_low"][d][1] for d in traces["stop"]),
                    "stopping changed a decision")
            if name=="last":
                row["stop_delta"]=interval(traces["all_low"],traces["stop"])
                row["window_delta"]=interval(traces["all_low"],traces["window"])
    return report


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    report=result()
    for m,views in report.items():
        for v,r in views.items():
            print(m,v,[(r[p]["asked"],r[p]["turns"],r[p]["positive_wrong"],r[p]["no_action_wrong"])
                        for p in ("all_low","stop","window")])
    buf=(json.dumps(report,ensure_ascii=False,sort_keys=True,indent=2,allow_nan=False)+"\n").encode()
    f=OUT/"referral_controls.json"
    if args.write:
        f.write_bytes(buf)
    require(f.read_bytes()==buf,"control drift")
