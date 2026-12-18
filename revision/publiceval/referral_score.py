"""Independent evaluation of position-tagged taxi referral edits on MultiWOZ 2.2."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import inf,ceil
from random import Random
from pathlib import Path
import argparse
import json
import numpy as np

from .score import require,safe,OUT
from .multiwoz.inputs import ROOT,read,COUNTS
from .tolerance import order
from engine.window import scan,critical_score,signature

DOC="428b38b6f0ccc65e6ddf6de981dd4333f74134590c721615b10af91d9760039f"
HERE=Path(__file__).resolve().parent
BASE=ROOT/"experiments"/"referrals"
FIELDS=["taxi-"+s for s in ("departure","destination","arriveby","leaveat")]
VIEWS={"last":0,"undo":1,"history":None}
MODELS=("local","prefix")


def truth(split):
    sessions={}
    duplicates=conflicts=0
    for j in range(1,COUNTS[split]+1):
        for d in json.loads(read(split,j)):
            key=d["dialogue_id"]
            require(key not in sessions,"duplicate dialogue")
            items=sessions[key]=[]
            for i,t in enumerate(d["turns"]):
                if t["speaker"]!="USER":
                    continue
                labels=[None]*4
                for frame in t["frames"]:
                    for s in frame["slots"]:
                        if s["slot"] not in FIELDS:
                            continue
                        col=FIELDS.index(s["slot"])
                        if "copy_from" in s:
                            action="COPY:"+s["copy_from"]
                        else:
                            require("start" in s and "exclusive_end" in s,"missing span")
                            action="LITERAL"
                        if labels[col]==action:
                            duplicates+=1
                        if labels[col] not in (None,action):
                            conflicts+=1
                            action="CONFLICT"
                        labels[col]=action
                items.append((i,tuple(labels)))
    require(len(sessions)==1000,"session count")
    return sessions,dict(duplicate=duplicates,conflict=conflicts)


def load(split):
    data,stat=truth(split)
    meta=json.loads((BASE/"meta.json").read_bytes())
    require(meta["slots"]==FIELDS,"slot order")
    classes=[meta["classes"][s] for s in FIELDS]
    labels=[[None if s=="NONE" else s for s in c] for c in classes]
    keys=[(d,t) for d,rows in data.items() for t,y in rows]
    n=len(keys)
    out={}
    with np.load(BASE/(split+".npz"),allow_pickle=False) as raw:
        require(keys==list(zip(raw["dialogue_id"].tolist(),raw["turn"].tolist())),"row order")
        for m in MODELS:
            a=raw[m+"_scores"]
            c=raw[m+"_confidence"]
            require(a.shape==(n,4,7) and c.shape==(n,4) and np.all(np.isfinite(c)),"bad shape")
            for j,items in enumerate(classes):
                require(np.isfinite(a[:,j,:len(items)]).all() and
                        np.isneginf(a[:,j,len(items):]).all(),"non-finite logit or bad padding")
            ordered=np.sort(a,axis=2)
            require(np.array_equal(ordered[:,:,-1]-ordered[:,:,-2],c),"confidence drift")
            pred=np.argmax(a,axis=2).tolist()
            conf=c.tolist()
            by=out[m]={}
            pos=0
            for d,rows in data.items():
                by[d]=[([y[j] for t,y in rows],
                        [labels[j][pred[pos+i][j]] for i in range(len(rows))],
                        [conf[pos+i][j] for i in range(len(rows))]) for j in range(4)]
                pos+=len(rows)
    unseen=Counter(y[j] for rows in data.values() for t,y in rows for j in range(4) if y[j] not in labels[j])
    stat.update(n=n,unseen=dict(unseen),action_sessions=sum(any(any(y) for _,y in v) for v in data.values()))
    return out,stat


def errors(sessions,always_none=False):
    counter=Counter()
    by={j:Counter() for j in FIELDS}
    copy=lambda a:a is not None and a.startswith("COPY:")
    for d,cols in sessions.items():
        turns=set()
        for j,(y,p,s) in enumerate(cols):
            for i,(a,b) in enumerate(zip(y,p)):
                if always_none:
                    b=None
                if a!=b:
                    turns.add(i)
                for c in [counter,by[FIELDS[j]]]:
                    c.update(dict(total=1,errors=int(a!=b),nonempty=int(bool(a)),
                        predicted=int(bool(b)),exact=int(bool(a) and a==b),copy=int(copy(a)),
                        predicted_copy=int(copy(b)),exact_copy=int(copy(a) and a==b),
                        copy_to_literal=int(copy(a) and b=="LITERAL"),
                        literal_to_copy=int(a=="LITERAL" and copy(b)),
                        wrong_copy=int(copy(a) and copy(b) and a!=b)))
        counter.update(dict(wrong_turns=len(turns),wrong_dialogues=int(bool(turns))))
    for c in [counter,*by.values()]:
        c["positive_f1"]=2*c["exact"]/(c["nonempty"]+c["predicted"]) if c["nonempty"]+c["predicted"] else None
        c["copy_f1"]=2*c["exact_copy"]/(c["copy"]+c["predicted_copy"]) if c["copy"]+c["predicted_copy"] else None
    return dict(counter,slots=by)


def maximum(cols,k):
    return max(critical_score(y,p,s,k) for y,p,s in cols)


def direct(seq,cancel):
    # Independent last-write interpreter. Do not renumber original positions.
    out=None
    for i,a in enumerate(seq):
        if i!=cancel and a is not None:
            out=(i,a)
    return out


def trial(sessions,q,k,stop):
    counts=Counter()
    trace={}
    for d,cols in sessions.items():
        touched=Counter()
        wrong=False
        positive=False
        relevant=False
        for y,p,s in cols:
            positive|=any(y)
            z=scan(p,s,q,k if stop else None,y.__getitem__)
            touched.update(z.asked)
            bad=signature(y,k)!=signature(z.final,k)
            if k==1:
                replay=any(direct(y,i)!=direct(z.final,i) for i in range(-1,len(y)))
                require(replay==bad,"deletion oracle mismatch")
            if k==0:
                require(bad==(direct(y,-1)!=direct(z.final,-1)),"last action mismatch")
            if k is None:
                require(bad==(y!=list(z.final)),"full history mismatch")
            require(bad==(critical_score(y,p,s,k)>q),"window theorem failed")
            wrong|=bad
            relevant|=any(y[i]!=p[i] for i in z.asked)
        n=sum(touched.values())
        counts.update(dict(asked=n,turns=len(touched),over_three=sum(t>3 for t in touched.values()),
            corrections=int(relevant),wrong=int(wrong),positive_wrong=int(wrong and positive),
            no_action_wrong=int(wrong and not positive),positive_asked=n if positive else 0,
            no_action_asked=0 if positive else n,sessions_asked=int(bool(n))))
        trace[d]=(n,int(wrong))
    return dict(counts),trace


def interval(a,b):
    # Paired percentile interval of totals at a fixed calibration threshold.
    require(set(a)==set(b),"unpaired sessions")
    rows=np.array([[b[d][j]-a[d][j] for j in range(2)] for d in sorted(a)],dtype=np.int64)
    rng=Random(14461)
    n=len(rows)
    z=[]
    for _ in range(10000):
        z.append(rows[[rng.randrange(n) for _ in range(n)]].sum(axis=0))
    values=np.sort(np.asarray(z),axis=0)
    return {name:dict(observed=int(rows[:,j].sum()),p025=int(values[249,j]),p975=int(values[9749,j]))
            for j,name in enumerate(("asked","wrong"))}


def result():
    require(sha256((HERE/"REFERRAL_PROTOCOL.md").read_bytes()).hexdigest()==DOC,"protocol changed")
    frozen=json.loads((HERE/"referral_freeze.json").read_bytes())
    for name,h in frozen["files"].items():
        require(sha256((ROOT/name).read_bytes()).hexdigest()==h,"method or prediction changed "+name)
    cal,dev_stat=load("dev")
    test,test_stat=load("test")
    report=dict(dev=dev_stat,test=test_stat,baseline=errors(test["local"],True))
    for m in MODELS:
        z=report[m]=dict(metrics=errors(test[m]))
        maxima={v:sorted(maximum(cols,k) for cols in cal[m].values()) for v,k in VIEWS.items()}
        for rule,r in {"family":order(1000,Fraction(1,10),Fraction(1,120)),
                       "marginal":ceil(1001*.9)}.items():
            data=z[rule]=dict(rank=r)
            cut={v:xs[r-1] if r<=1000 else inf for v,xs in maxima.items()}
            for v,k in VIEWS.items():
                row=data[v]=dict(threshold=safe(cut[v]))
                traces={}
                for policy,q,stop in (("none",-inf,True),("all_low",cut["history"],False),
                                      ("stop",cut["history"],True),("window",cut[v],True)):
                    row[policy],traces[policy]=trial(test[m],q,k,stop)
                require(row["stop"]["wrong"]==row["all_low"]["wrong"],"early stopping changed risk")
                if m=="prefix" and rule=="family":
                    row["delta"]=interval(traces["all_low"],traces["window"])
                    if k==0:
                        row["criterion_met"]=(row["all_low"]["wrong"]<=100 and row["window"]["wrong"]<=100
                                              and row["all_low"]["asked"]>row["window"]["asked"])
    return report


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    z=result()
    print(z["dev"],z["test"])
    for m in MODELS:
        print(m,{k:v for k,v in z[m]["metrics"].items() if k!="slots"})
        for v in VIEWS:
            r=z[m]["family"][v]
            print(v,"threshold",r["threshold"],"zero | all | stop | window (asked, wrong)",
                  [(r[p]["asked"],r[p]["wrong"]) for p in ("none","all_low","stop","window")],r.get("delta"))
    target=OUT/"referrals.json"
    buf=(json.dumps(z,sort_keys=True,indent=2,ensure_ascii=False,allow_nan=False)+"\n").encode()
    if args.write:
        target.write_bytes(buf)
    require(target.read_bytes()==buf,"evaluation drift")
