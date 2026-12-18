"""Analytic stress test of erroneous simulated replies. Error rates are hypothetical."""
import json
import argparse
from .refcompare import prepare
from .referral_score import VIEWS,OUT,require
from engine.window import window,critical_score

RATES=(0,.001,.005,.01,.02,.05,.1)


def analyse(data,k,threshold,active):
    exposures=[]
    for d,cols in data.items():
        if (active is not None and any(any(y) for y,p,s in cols)!=active):
            continue
        ok=True
        exposed=0
        turns=set()
        for y,p,s in cols:
            ok&=critical_score(y,p,s,k)<=threshold
            for i in window(y,k):
                if s[i]<=threshold:
                    exposed+=1
                    turns.add(i)
        exposures.append((ok,exposed,len(turns)))
    n=len(exposures)
    def expected(p,unit):
        return n-sum((1-p)**row[unit] for row in exposures if row[0])
    def crossing(unit):
        # Maximum p in [0,1] yielding expected error fraction <=.10 in this fixed subset.
        if expected(0,unit)>n/10:
            return None
        if expected(1,unit)<=n/10:
            return 1.
        l,r=0.,1.
        for _ in range(55):
            a=(l+r)/2
            if expected(a,unit)<=n/10:
                l=a
            else:
                r=a
        return round(l,8)
    return dict(n=n,wrong_at_zero=int(expected(0,1)),success_exposed=sum(v for ok,v,t in exposures if ok),
       independent_field={str(p):round(expected(p,1),7) for p in RATES},
       independent_turn={str(p):round(expected(p,2),7) for p in RATES},
       field_10pct=crossing(1),turn_10pct=crossing(2))


def result():
    rows=prepare("test")
    controls=json.loads((OUT/"referral_controls.json").read_bytes())
    original=json.loads((OUT/"referrals.json").read_bytes())["prefix"]["family"]
    z={}
    for name,method in [("original","prefix"),("gap","prefix"),("logistic","logistic"),("learned","learned")]:
        scores=original if name=="original" else controls[method]
        z[name]={}
        for view,k in VIEWS.items():
            d=z[name][view]={}
            for policy in ("stop","window"):
                q=scores[view if policy=="window" else "history"]["threshold"]
                d[policy]={key:analyse(rows[method],k,q,active) for key,active in
                           [("all",None),("active",True),("other",False)]}
                for key,cnt in [("all","wrong"),("active","positive_wrong"),("other","no_action_wrong")]:
                    require(d[policy][key]["wrong_at_zero"]==scores[view][policy][cnt],"zero error mismatch")
    return z


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    z=result()
    for name,views in z.items():
        print(name,views["last"]["stop"]["active"])
    buf=(json.dumps(z,sort_keys=True,ensure_ascii=False,allow_nan=False,indent=2)+"\n").encode()
    path=OUT/"fragility.json"
    if args.write:
        path.write_bytes(buf)
    require(path.read_bytes()==buf,"analytic stress drift")
