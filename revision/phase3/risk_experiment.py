"""Post hoc, leave-one-scenario-out diagnostic. No real-user inference."""
from collections import Counter,defaultdict
from itertools import combinations,product
from math import inf
import argparse
import json
from .score import OUT,read
from .confirm_experiment import MODELS
from engine.coverage import cutoff
from engine.risk import calibration_risk,resolve


def check(ok):
    if not ok:
        raise AssertionError("risk experiment mismatch")


def data(nominal):
    X=read("inputs")
    Q=read("qwen05")
    for line in (OUT/"mandarin_cases.jsonl").read_bytes().splitlines():
        c=json.loads(line)
        i=c["id"]
        x=X[i]
        d=c["runs"][nominal]["draft"]
        y=c["gold"]
        if not isinstance(d,dict) or not isinstance(y,dict):
            continue
        others=[c["runs"][key]["draft"] for key in MODELS if key!=nominal]
        votes=[v for v in [*others,c["source"],Q[i]["baseline"]] if isinstance(v,dict)]
        s={j:sum(v.get(j)==d.get(j) for v in votes) for j in x["names"]}
        yield i,x,d,y,s


def system(x,bind,u):
    b=x["values"]
    z={}
    pending=list(b)
    for _ in range(len(b)):
        for j in pending.copy():
            if set(x["parents"].get(j,{}))<=z.keys():
                pending.remove(j)
                v=u.get(j,bind.get(j))
                z[j]=v if v is not None else b[j]+sum(
                    w*(z[i]-b[i]) for i,w in x["parents"].get(j,{}).items())
    check(not pending)
    return z[x["target"]]


def risk(x,d,y,s,restore):
    u={j:[0,1,None] if restore else [0,1] for j in s}
    b=x["values"]
    a=x["parents"]
    ts=[x["target"]]
    err=[i for i in s if d.get(i)!=y.get(i)]
    z=calibration_risk(b,a,ts,d,y,u,s)
    cmds=[{j:v for j,v in zip(s,c) if v!="skip"} for c in product(*[["skip"]+u[i] for i in s])]
    target=[system(x,y,c) for c in cmds]
    sig={}
    def behavior(table):
        idx=tuple(sorted(table.items()))
        if idx not in sig:
            sig[idx]=[system(x,table,c) for c in cmds]
        return sig[idx]
    h=-inf
    for size in range(1,len(err)+1):
        for part in combinations(err,size):
            hybrid={j:q[j] for j in s for q in [d if j in part else y] if j in q}
            if behavior(hybrid)!=target:
                h=max(h,min(s[j] for j in part))
    check(h==z.score)
    return dict(raw=max((s[j] for j in err),default=-inf),robust=h,
                behavior=behavior,target=target,future=u,different=behavior(d)!=target)


def run(nominal,restore):
    rows=[]
    maxima={z:defaultdict(lambda:-inf) for z in ("raw","robust")}
    for uid,x,d,y,s in data(nominal):
        r=risk(x,d,y,s,restore)
        for z in maxima:
            group=x["group"]
            maxima[z][group]=max(maxima[z][group],r[z])
        rows.append((uid,x,d,y,s,r))
    result=dict(n=len(rows),groups=len(maxima["raw"]),wrong_before=sum(int(r["different"]) for *_,r in rows),
            lower_risk=sum(r["robust"]<r["raw"] for *_,r in rows))
    for name in ("all_low","raw_scan","robust_scan"):
        stat=Counter()
        wrong=set()
        failures=set()
        thresholds=Counter()
        for uid,x,d,y,s,r in rows:
            which="robust" if name=="robust_scan" else "raw"
            group=x["group"]
            q=cutoff([v for g,v in maxima[which].items() if g!=group],.1)
            low={i for i in s if s[i]<=q}
            thresholds[str(q)]+=1
            if name=="all_low":
                checked=low
                after={j:t[j] for j in s for t in [y if j in low else d] if j in t}
            else:
                out=resolve(x["values"],x["parents"],[x["target"]],d,r["future"],s,q,y.get)
                checked=set(out["checked"])
                check(checked<=low)
                after=out["draft"]
            bad=r["behavior"](after)!=r["target"]
            check(not bad or r["robust"]>q)
            if bad:
                wrong.add(group)
            if r[which]>q:
                failures.add(group)
            stat.update(dict(asked=len(checked),wrong=int(bad),wrong_table=int(y!=after),
                             untouched=int(not checked)))
        result[name]=dict(stat,wrong_groups=len(wrong),score_exceed_groups=len(failures),
                          threshold_counts=dict(thresholds))
    check(result["all_low"]["wrong"]==result["raw_scan"]["wrong"])
    return result


def result():
    return {m:{key:run(m,restore) for key,restore in (("pin",False),("release",True))} for m in MODELS}


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    z=result()
    for m,zs in z.items():
        for key,r in zs.items():
            print(m,key,r["n"],r["groups"],r["lower_risk"],r["wrong_before"],
                [(r[f]["asked"],r[f]["wrong"],r[f]["wrong_table"]) for f in ("all_low","raw_scan","robust_scan")])
    f=OUT/"affine_risk.json"
    buf=(json.dumps(z,ensure_ascii=False,sort_keys=True,indent=2,allow_nan=False)+"\n").encode()
    if args.write:
        f.write_bytes(buf)
    check(f.read_bytes()==buf)
