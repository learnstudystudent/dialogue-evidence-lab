"""Post hoc controls. Reuse the entire-dialogue split, errors and confidence protocol."""
import argparse
import json
from hashlib import sha256
from .baselines.audit import OUT as BASE, PINS
from .replicate import labelled, load_slots, threshold, evaluate, interval, require, OUT, order

NAMES=("gap","iso","logistic","learned")


def joined(name,split):
    rows=(load_slots if name=="crosswoz" else labelled)(split)
    blob=(BASE/"meta.json").read_bytes()
    require(sha256(blob).hexdigest()==PINS["meta"],"modified baseline metadata")
    corpus=json.loads(blob)["corpora"][name]
    frozen=(BASE/name/(split+".jsonl")).read_bytes()
    require(sha256(frozen).hexdigest()==corpus["sha"][split],"modified baseline export")
    for (d,t,wrong,slots,scores),record in zip(rows,map(json.loads,frozen.splitlines()),strict=True):
        labels=corpus["classes"]
        require(d==record["dialogue_id"] and t==record["turn"],"row mismatch")
        require(list(scores["gap"])==list(scores["learned"])==labels,"class order mismatch")
        for m in ("iso","logistic"):
            score=record[m]
            require(len(score)==len(labels) and all(0<=v<=1 for v in score),"invalid scores")
            scores[m]=dict(zip(labels,score))
    return rows


def run(name,split):
    cal=joined(name,split)
    test=joined(name,"test")
    n=len({d for d,*_ in cal})
    require(n==len({d for d,*_ in test}),"split size mismatch")
    out=dict(n=n,test_turns=len(test))
    for key,mult in (("four",4),("two_reference",2),("single",1)):
        k=order(n,.1,.05/mult)
        traces={}
        z=out[key]=dict(rank=k)
        for m in NAMES:
            q=threshold(cal,m,k)
            z[m],traces[m],_=evaluate(test,m,q)
            z[m]["ties_at_boundary"]=sum(v==q for *_,s in test for v in s[m].values())
        if key=="four":
            z["learned_minus"]={m:interval(traces[m],traces["learned"]) for m in NAMES[:-1]}
    return out


def result():
    return dict(crosswoz=run("crosswoz","val"),multiwoz=run("multiwoz","dev"))


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    obj=result()
    for name,r in obj.items():
        for key in ("four","two_reference","single"):
            z=r[key]
            print(name,key,z["rank"],"fields | turns | over three | residual sessions | ties")
            for m in NAMES:
                print(m,*[z[m][k] for k in ("asked_fields","asked_turns","over_three",
                                          "wrong_dialogues","ties_at_boundary")])
        print(r["four"]["learned_minus"])
    buf=(json.dumps(obj,ensure_ascii=False,indent=2,sort_keys=True)+"\n").encode()
    path=OUT/"controls.json"
    if args.write:
        path.write_bytes(buf)
    require(path.read_bytes()==buf,"post hoc comparison drift")
