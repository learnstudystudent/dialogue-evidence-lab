"""Exploratory, more conservative dialogue-level tolerance thresholds.

The order is derived from n, alpha and delta before seeing the scores.
No per-model or per-split performance search. This analysis was added after
the first calibration results, and is not part of the preregistered comparison.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import comb,inf
import argparse
import json
from .score import load,FOLDERS,OUT,trial,safe


def order(n,alpha,delta):
    a,d=F(str(alpha)),F(str(delta))
    if not 0<a<1 or not 0<d<1 or type(n) is not int or n<1:
        raise ValueError("invalid tolerance limit")
    # Exact rational binomial upper tail. k=n+1 means never accept.
    p=1-a
    z=F()
    for i in range(n,-1,-1):
        z+=comb(n,i)*p**i*a**(n-i)
        if z>d:
            return i+1
    raise ArithmeticError("unreachable binomial tail")


def eval_all(names):
    cal,ts=load("val",names),load("test",names)
    rules=[(m,rule) for m in names for rule in cal[0]["runs"][m]["scores"]]+[(None,"universal")]
    n=len(set(r["id"] for r in cal))
    test_n=len(set(r["id"] for r in ts))
    out={}
    for mult in (1,len(rules)):
        k=order(n,F(1,10),F(1,20*mult))
        summary=dict(n=n,k=k,delta="1/"+str(20*mult),rules={})
        for m,policy in rules:
            z=defaultdict(lambda:-inf)
            for row in cal:
                score=row["envelope"] if m is None else (
                    -inf if row["runs"][m]["correct"] else row["runs"][m]["scores"][policy])
                z[row["id"]]=max(z[row["id"]],score)
            q=sorted(z.values())[k-1] if k<=n else inf
            if m is None:
                bad=len({row["id"] for row in ts if row["envelope"]>q})
                summary["rules"]["all_candidates"]=dict(threshold=safe(q),bad_dialogues=bad,dialogues=test_n)
                for key in names:
                    summary["rules"][key+"_universal"]=trial(ts,key,q,"envelope")[0]
            else:
                summary["rules"][m+"_"+policy]=trial(ts,m,q,policy)[0]
        out["individual" if mult==1 else "family"]=summary
    return out


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    ap.add_argument("--preliminary",action="store_true")
    args=ap.parse_args()
    r=eval_all(["svm","q15"] if args.preliminary else list(FOLDERS))
    for key,z in r.items():
        print(key,"rank",z["k"])
        for name,row in z["rules"].items():
            print(name,row.get("accepted"),row.get("wrong"),row["bad_dialogues"])
    if not args.preliminary:
        raw=(json.dumps(r,ensure_ascii=False,sort_keys=True,indent=2)+"\n").encode()
        f=OUT/"tolerance.json"
        if args.write:
            f.write_bytes(raw)
        if f.read_bytes()!=raw:
            raise ValueError("report drift")
