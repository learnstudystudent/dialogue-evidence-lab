"""Re-score frozen model views and compare observable discrepancies exactly."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import random
from pathlib import Path
from engine.evidence import decision,read_edit
from engine.separator import world,separate
from experiments.strong.infer import validate,load_inputs,HERE as STRONG

ROOT=Path(__file__).resolve().parents[1]
HERE=ROOT/"phase3"
OUT=ROOT/"reports"/"phase3"
EXP=ROOT/"experiments"/"phase3"
DIGEST={
    "inputs":"87ed2b9d60330fa0ba293d6472119fbc2a3fdd99e62664aafec7ba042fd20c70",
    "gold":"b004e7a9d09e7242c086568f93399970d980cbe3b74b7052b6e8ccf35acbc168",
    "qwen05":"8e3779a702e252402088e43d6f3c9403d4511eb6cf2bef58a7a59ab1120b2a4b",
    "qwen15":"f03d38fc96512fc9754ea8f591ae37e5e10aaaef1b4c56ea601bbbb5540f99fd",
}


def check(cond,msg="check failed"):
    if not cond:
        raise ValueError(msg)


def read(name):
    data=(EXP/(name+".jsonl")).read_bytes()
    check(sha256(data).hexdigest()==DIGEST[name],name)
    items=[json.loads(s) for s in data.splitlines()]
    rows={x["id"]:x for x in items}
    check(len(rows)==len(items)==120)
    return rows


def direct(x,pins):
    if not isinstance(pins,dict):
        return pins
    base=x["values"]
    parents=x["parents"]
    y={}
    def val(j):
        if j not in y:
            if j in pins:
                y[j]=pins[j]
            else:
                y[j]=base[j]+sum(w*(val(i)-base[i]) for i,w in parents[j].items())
        return y[j]
    return val(x["target"])


def contrast(x,p,q):
    """Return a target counterexample or proof status, conditional on BOTH states."""
    if not all(isinstance(d,dict) for d in (p,q)):
        return "not_pair",None
    if p==q:
        return "same_table",None
    left,right=[world(x["values"],x["parents"],pins) for pins in (p,q)]
    w=separate(left,right,[x["target"]])
    if w is None:
        return "invisible",None
    a=dict(w.assignments)
    check(direct(x,p|a)!=direct(x,q|a),"witness failed in independent equations")
    return ("future" if a else "now"),w.as_dict()


def audit_one(x,y,d,other):
    r=decision(x["edit"],x["values"],d,other)
    is_dict=type(d) is dict
    names=sorted(k for k in x["names"] if k in x["edit"])
    flags={"pass_all":False,"review_all":True,
           "mentions":is_dict and sorted(d)!=names,
           "double":r["double"],"evidence":r["alert"],
           "either":r["either"],"discrepancy":r["discrepancy"]}
    # No reference enters flags, checks or this comparison.
    deployed,trial=contrast(x,d,r["source"])
    truth=y["edits"]
    kind,oracle=contrast(x,d,truth)
    hidden=kind in ("invisible","future")
    check(hidden==(is_dict and type(truth) is dict and d!=truth and direct(x,d)==y["answer"]))
    extra=lost=wrong=[]
    if type(d) is dict and type(truth) is dict:
        extra=sorted(d.keys()-truth.keys())
        lost=sorted(truth.keys()-d.keys())
        wrong=sorted(i for i in d.keys()&truth.keys() if d[i]!=truth[i])
    return dict(draft=d,second=other,correct=d==truth,answer=direct(x,d),
        answer_correct=direct(x,d)==y["answer"],valid_table=is_dict,
        source_correct=r["source"]==truth,source=r["source"],status=r["status"],
        fields=r["fields"],flags=flags,hidden=hidden,posthoc=kind,oracle_witness=oracle,
        draft_vs_source=deployed,source_witness=trial,extra=extra,missing=lost,wrong_value=wrong)


def summarize(rows):
    valid=[p for p in rows if p["valid_table"]]
    bad=[p for p in valid if not p["correct"]]
    ok=[p for p in valid if p["correct"]]
    h=[p for p in valid if p["hidden"]]
    flags={}
    for name in rows[0]["flags"]:
        fp=sum(p["flags"][name] for p in ok)
        tp=sum(p["flags"][name] for p in bad)
        flags[name]=dict(tp=tp,fp=fp,miss=len(bad)-tp,clean=len(ok)-fp,reviewed=tp+fp,
          passed=len(valid)-tp-fp,hidden_detected=sum(p["flags"][name] for p in h))
    return dict(n=len(rows),exact=sum(p["correct"] for p in rows),
        target_correct=sum(p["answer_correct"] for p in rows),
        tables=len(valid),bad_tables=len(bad),good_tables=len(ok),
        true_ask=sum(p["draft"]=="?" and p["correct"] for p in rows),
        asked=sum(p["draft"]=="?" for p in rows),invalid=sum(p["draft"]=="INVALID" for p in rows),
        hidden=len(h),hidden_invisible=sum(p["posthoc"]=="invisible" for p in h),
        hidden_future=sum(p["posthoc"]=="future" for p in h),
        hidden_extra=sum(bool(p["extra"]) for p in h),hidden_missing=sum(bool(p["missing"]) for p in h),
        hidden_value=sum(bool(p["wrong_value"]) for p in h),policies=flags,
        source_diagnoses=dict(Counter(p["draft_vs_source"] for p in rows)))


def bootstrap(cases,model):
    # Differences in accuracy and the signed differences in TPR and FPR, with
    # all items in a group moving together. Invalid denominators are skipped.
    groups=sorted(set(d["group"] for d in cases))
    blocks=[]
    for group in groups:
        r=[x["runs"][model] for x in cases if x["group"]==group]
        good=[p for p in r if p["valid_table"] and p["correct"]]
        bad=[p for p in r if p["valid_table"] and not p["correct"]]
        delta=lambda p:int(p["flags"]["evidence"])-int(p["flags"]["double"])
        blocks.append((sum(p["source_correct"]-p["correct"] for p in r),len(r),
                      sum(map(delta,bad)),len(bad),sum(map(delta,good)),len(good)))
    rng=random.Random(4253)
    samples=[[],[],[]]
    for _ in range(10000):
        bs=[rng.choice(blocks) for _ in blocks]
        a=list(map(sum,zip(*bs)))
        for j,acc in enumerate(samples):
            if a[2*j+1]:
                acc.append(a[2*j]/a[2*j+1])
    def interval(a):
        if not a:
            return None
        a.sort()
        n=len(a)
        return {"resamples":n,"p025":round(a[int((n-1)*.025)],6),
                "p975":round(a[int((n-1)*.975)],6)}
    return dict(zip(("source_minus_model","evidence_minus_double_detection","evidence_minus_double_false_alarm"),
                    map(interval,samples)))


def run():
    fr=json.loads((HERE/"freeze.json").read_bytes())
    for f,dig in fr["files"].items():
        check(sha256((ROOT/f).read_bytes()).hexdigest()==dig,"frozen input drift "+f)
    X,Y,Q,R=(read(s) for s in ("inputs","gold","qwen05","qwen15"))
    check(X.keys()==Y.keys()==Q.keys()==R.keys())
    check(len(set(x["group"] for x in X.values()))==24)
    raw={}
    for m in ("05_compact","15_compact","40_json","40_vector","40_compact"):
        mode=m.split("_")[1]
        v=validate(STRONG/("qwen"+m+".jsonl"),load_inputs(),mode)
        raw[m]={p["id"]:p["edits"] for p in v}
    cases=[]
    exact=Counter()
    target=Counter()
    for k,x in X.items():
        y=Y[k]
        check(y["group"]==x["group"] and direct(x,y["edits"])==y["answer"],"gold response")
        check(Q[k]["baseline"]==R[k]["baseline"])
        pairs={"q05":(Q[k]["edits"],Q[k]["check_edits"]),
               "q15":(R[k]["edits"],R[k]["check_edits"]),
               "q40":(raw["40_json"][k],raw["40_vector"][k]),
               "q05_compact":(raw["05_compact"][k],Q[k]["edits"]),
               "q15_compact":(raw["15_compact"][k],R[k]["edits"]),
               "q40_compact":(raw["40_compact"][k],raw["40_json"][k])}
        runs={m:audit_one(x,y,d,o) for m,(d,o) in pairs.items()}
        rd=read_edit(x["edit"],x["values"])
        base=dict(empty={},nearest=Q[k]["baseline"],source=rd.hypothesis,
            q05_check=Q[k]["check_edits"],q15_check=R[k]["check_edits"],
            q40_check=raw["40_vector"][k])
        for m,(d,o) in pairs.items():
            base[m]=d
            base[m+"_gate"]=decision(x["edit"],x["values"],d,o)["preview"]
        for key,pred in base.items():
            exact[key]+=int(pred==y["edits"])
            target[key]+=int(direct(x,pred)==y["answer"])
        cases.append(dict(id=k,group=x["group"],instruction=x["edit"],gold=y["edits"],
            gold_answer=y["answer"],target=x["target"],source=rd.hypothesis,
            evidence=[e.__dict__ for e in rd.evidence],unresolved=rd.unresolved,runs=runs))
    info={m:summarize([d["runs"][m] for d in cases]) for m in cases[0]["runs"]}
    boot={m:bootstrap(cases,m) for m in ("q05","q15","q40")}
    return dict(n=len(cases),groups=24,ambiguous=sum(d["gold"]=="?" for d in cases),
                exact_all=dict(exact),target_all=dict(target),models=info,bootstrap=boot),cases


def dump(run,folder,write):
    scores,cases=run
    texts={"mandarin.json":json.dumps(scores,ensure_ascii=False,indent=2,sort_keys=True)+"\n",
           "mandarin_cases.jsonl":"".join(json.dumps(d,ensure_ascii=False,sort_keys=True)+"\n" for d in cases)}
    if write:
        folder.mkdir(parents=True,exist_ok=True)
    for name,txt in texts.items():
        path=folder/name
        if write:
            path.write_bytes(txt.encode())
        check(path.read_bytes()==txt.encode(),"output drift "+name)
    print("PASS",scores["exact_all"])
    for k,r in scores["models"].items():
        print(k,r["tables"],r["hidden"],r["hidden_invisible"],r["policies"]["evidence"])


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    a=ap.parse_args()
    dump(run(),OUT,a.write)
