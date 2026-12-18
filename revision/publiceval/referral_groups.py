"""Post hoc diagnostic for rare-action sessions. No group is used at inference."""
from fractions import Fraction
from math import inf
from hashlib import sha256
import json
import argparse
from .referral_score import OUT,BASE,VIEWS,load,maximum,trial,interval,order,require,safe


def result():
    for name,h in {"dev.npz":"00305fa6e5229f14c70ea03ca982755698329f43c209f67371dffb1c30dea8a8",
     "test.npz":"8092c3b57b685dec34068d3443227aafe22583abbd79aee4d27ac3755014321a",
     "meta.json":"f14d8ffd2bf24d0cb8114f63bf6470f3e7643023ad382301aee02eb088d49f34"}.items():
        require(sha256((BASE/name).read_bytes()).hexdigest()==h,"prediction drift")
    cal=load("dev")[0]["prefix"]
    test=load("test")[0]["prefix"]
    cuts={}
    out={}
    for name,k in VIEWS.items():
        by={}
        cut=-inf
        for flag in (True,False):
            maxima=sorted(maximum(cols,k) for cols in cal.values() if any(any(y) for y,p,s in cols)==flag)
            n=len(maxima)
            rank=order(n,Fraction(1,10),Fraction(1,120))
            bound=maxima[rank-1] if rank<=n else inf
            cut=max(cut,bound)
            by["active" if flag else "other"]=dict(n=n,rank=rank,q=safe(bound))
        cuts[name]=cut
        out[name]=dict(calibration=by,threshold=safe(cut))
    for name,k in VIEWS.items():
        t=out[name]
        rows={}
        for policy,q,stop in (("all_low",cuts["history"],False),("stop",cuts["history"],True),
                              ("window",cuts[name],True)):
            t[policy],rows[policy]=trial(test,q,k,stop)
        require(all(rows["stop"][d][1]==rows["all_low"][d][1] for d in rows["stop"]),"risk change")
        if k==0:
            t["stop_delta"]=interval(rows["all_low"],rows["stop"])
            t["window_delta"]=interval(rows["all_low"],rows["window"])
    # Fixed-threshold paired difference under the original marginal population design.
    orig=json.loads((OUT/"referrals.json").read_bytes())["prefix"]["family"]
    q=orig["history"]["threshold"]
    a,x=trial(test,q,0,False)
    b,y=trial(test,q,0,True)
    require(a==orig["last"]["all_low"] and b==orig["last"]["stop"],"original results drifted")
    require(all(x[d][1]==y[d][1] for d in x),"paired residuals differ")
    out["original_fixed_threshold"]=interval(x,y)
    return out


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    z=result()
    print(z["last"])
    print(z["undo"])
    print(z["original_fixed_threshold"])
    target=OUT/"referral_groups.json"
    buf=(json.dumps(z,sort_keys=True,indent=2,ensure_ascii=False,allow_nan=False)+"\n").encode()
    if args.write:
        target.write_bytes(buf)
    require(target.read_bytes()==buf,"group drift")
