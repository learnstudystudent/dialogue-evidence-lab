"""External evaluation. The only MultiWOZ code path that reads held-out labels."""
from collections import defaultdict, Counter
import argparse
from hashlib import sha256
from math import isfinite,inf,ceil
from random import Random
import json
from .data import ROOT
from .score import HERE,OUT,require,safe
from .slot_score import load_slots
from .multiwoz.inputs import read,COUNTS,OUT as MW
from .tolerance import order

EXPECTED={
  "dev":"b36818e513360b83280157169b1038054c9d7f8d87bff06ae7858fb0e7a28d6a",
  "test":"dcdff342037c52afb753c9d25483e6d5e07a8ad2cdde361eb820262b6f793afb",
  "meta":"16f43733ec06d63f646f3071efe65c1fbd1c7e75bc370eb2217f26e966598a0a"}


def predictions(split):
    blob=(MW/(split+".jsonl")).read_bytes()
    md=(MW/"meta.json").read_bytes()
    require(sha256(md).hexdigest()==EXPECTED["meta"] and sha256(blob).hexdigest()==EXPECTED[split],
            "unfrozen predictions")
    classes=json.loads(md)["classes"]
    raw=list(map(json.loads,blob.splitlines()))
    require(len(classes)==46 and len(set(classes))==46,"class error")
    for item in raw:
        require(len(item["confidence"])==len(item["logits"])==46
                and all(isfinite(x) for x in item["logits"])
                and all(isfinite(x) and 0<=x<=1 for x in item["confidence"])
                and set(item["slots"])<=set(classes),"bad scores")
    return raw,classes


def labelled(split):
    raw,classes=predictions(split)
    truth={}
    for k in range(1,COUNTS[split]+1):
        for session in json.loads(read(split,k)):
            for pos,t in enumerate(session["turns"]):
                if t["speaker"]!="USER":
                    continue
                idx=(session["dialogue_id"],pos)
                require(idx not in truth,"repeated identifier")
                truth[idx]={s for frame in t["frames"] for s in frame["state"]["requested_slots"]}
    require(list(truth)==[(r["dialogue_id"],r["turn"]) for r in raw],"alignment")
    require(len(set(d for d,t in truth))==1000,"wrong session count")
    return [(d,t,truth[d,t]^set(r["slots"]),set(r["slots"]),
        dict(gap=dict(zip(classes,map(abs,r["logits"]))),learned=dict(zip(classes,r["confidence"]))))
          for (d,t),r in zip(truth,raw)]


def threshold(rows,m,k):
    maxima=defaultdict(lambda:-inf)
    for d,t,wrong,_,scores in rows:
        maximum=max((scores[m].get(j,inf) for j in wrong),default=-inf)
        maxima[d]=max(maxima[d],maximum)
    return sorted(maxima.values())[k-1] if k<=len(maxima) else inf


def evaluate(rows,m,q):
    by=defaultdict(lambda:[0,0,0])
    stats=Counter()
    missing=Counter()
    trace=[]
    for d,t,wrong,slots,scores in rows:
        score=scores[m]
        unseen=wrong-score.keys()
        missing.update(unseen)
        ask={j for j,v in score.items() if v<=q}
        after=wrong-ask
        stats.update({"asked_fields":len(ask),"asked_turns":int(bool(ask)),
             "over_three":int(len(ask)>3),"wrong_turns":int(bool(after)),
             "wrong_fields":len(after),"fixed_fields":len(wrong&ask),
             "missed_requests":len(after-slots),"extra_requests":len(after&slots),
             "unknown_labels":len(unseen)})
        b=by[d]
        b[0]+=len(ask)
        b[1]+=int(bool(ask))
        b[2]=int(bool(b[2] or after))
        trace.append(dict(dialogue_id=d,turn=t,ask=sorted(ask),wrong_after=sorted(after)))
    stats["wrong_dialogues"]=sum(b[2] for b in by.values())
    stats["no_questions"]=len(rows)-stats["asked_turns"]
    return dict(**stats,threshold=safe(q),out_of_vocabulary=dict(missing)),dict(by),trace


def interval(before,after):
    groups=sorted(before)
    require(set(groups)==set(after),"unpaired")
    rows=[tuple(a-b for a,b in zip(after[i],before[i])) for i in groups]
    rng=Random(61261)
    bs=[[],[],[]]
    n=len(groups)
    for _ in range(10000):
        # Paired bootstrap of whole dialogue sessions, frozen threshold.
        counts=map(sum,zip(*(rows[rng.randrange(n)] for i in range(n))))
        for col,value in zip(bs,counts):
            col.append(value)
    out={}
    for i,key in enumerate(("asked_fields","asked_turns","wrong_dialogues")):
        z=sorted(bs[i])
        out[key]={"observed":sum(r[i] for r in rows),"p025":z[249],"p975":z[9749]}
    return out


def run(cal,test):
    n=len({r[0] for r in cal})
    require(n==len({r[0] for r in test}),"expected equal-sized dialogue splits")
    stats=dict(n=n,test_turns=len(test),calibration_turns=len(cal),
              before=dict(wrong_turns=sum(bool(r[2]) for r in test),wrong_fields=sum(len(r[2]) for r in test),
                          wrong_dialogues=len({r[0] for r in test if r[2]})),
              unknown_on_calibration=sorted({j for r in cal for j in r[2]-r[4]["learned"].keys()}))
    ranks={"two_95":order(n,.10,.025),"single_95":order(n,.10,.05),
           "marginal":ceil((n+1)*9/10)}
    snapshots=[]
    for rule,rank in ranks.items():
        by={}
        results={"rank":rank}
        for method in ("gap","learned"):
            q=threshold(cal,method,rank)
            results[method],by[method],trace=evaluate(test,method,q)
            if method=="learned" and rule=="two_95":
                snapshots=trace
        if rule=="two_95":
            results["delta"]=interval(by["gap"],by["learned"])
            results["criterion_met"]=(all(10*results[m]["wrong_dialogues"]<=n for m in ("gap","learned"))
                         and results["learned"]["asked_fields"]<results["gap"]["asked_fields"])
        stats[rule]=results
    return stats,snapshots


def result():
    for f,h in json.loads((HERE/"replication_freeze.json").read_bytes())["files"].items():
        require(sha256((ROOT/f).read_bytes()).hexdigest()==h,"frozen method changed")
    en,logs=run(labelled("dev"),labelled("test"))
    zh,_=run(load_slots("val"),load_slots("test"))
    return dict(multiwoz=en,crosswoz=zh),logs


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    scores,trace=result()
    for corpus,s in scores.items():
        print(corpus,s["n"],s["before"],s["unknown_on_calibration"])
        print(s["two_95"])
    for name,text in (("replication.json",json.dumps(scores,ensure_ascii=False,indent=2,sort_keys=True)+"\n"),
       ("multiwoz_cases.jsonl","".join(json.dumps(z,ensure_ascii=False,sort_keys=True)+"\n" for z in trace))):
        f=OUT/name
        if args.write:
            f.write_bytes(text.encode())
        require(f.read_bytes()==text.encode(),"evaluation drift")
