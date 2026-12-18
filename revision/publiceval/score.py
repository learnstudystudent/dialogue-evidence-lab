"""Verify frozen files, calibrate on whole validation dialogues, score only on test."""
from collections import Counter, defaultdict
import argparse
from hashlib import sha256
from math import inf, isfinite,sqrt
from pathlib import Path
import json
from .data import ROOT,turns
from engine.coverage import SetAudit,cutoff

HERE=Path(__file__).resolve().parent
FOLDERS={
   "svm":ROOT/"experiments"/"requests",
   "q15":ROOT/"experiments"/"crosswoz",
   "q40":ROOT/"experiments"/"strong"/"requests",
}
OUT=ROOT/"reports"/"phase3"


def require(v,why):
    if not v:
        raise ValueError(why)


def read(folder,split,order):
    f=folder/(split+".jsonl")
    raw=f.read_bytes()
    if folder==FOLDERS["svm"]:
        md=json.loads((folder/"meta.json").read_bytes())
        sha=md["sha"][split]
    else:
        md=json.loads(f.with_suffix(".meta.json").read_bytes())
        sha=md["predictions_sha256"]
    require(sha256(raw).hexdigest()==sha,"wrong model digest")
    pred=[json.loads(line) for line in raw.splitlines()]
    require([(z["dialogue_id"],z["turn"]) for z in pred]==order,"wrong order")
    for row in pred:
        require(isfinite(row["confidence"]),"invalid score")
        req=row["slots"]
        require(req=="INVALID" or type(req) is list and req==sorted(set(req)),"not a set")
    return pred


def load(split,names):
    gold=turns(split,labels=True)
    ids=[(x.dialogue_id,x.turn) for x in gold]
    require(len(set(ids))==len(ids),"nonunique")
    vocab=tuple(json.loads((FOLDERS["svm"]/"meta.json").read_bytes())["classes"])
    outputs={k:read(FOLDERS[k],split,ids) for k in names}
    cases=[]
    for i,g in enumerate(gold):
        r=outputs["svm"][i]
        require(abs(r["gap"]-min(map(abs,r["logits"])))<1e-7,"gap changed")
        require(all((w>0)==(k in r["slots"]) or w==0 for k,w in zip(vocab,r["logits"])),"class order")
        item=SetAudit(vocab,frozenset(r["slots"]),tuple(map(abs,r["logits"])),r["confidence"])
        expected=list(g.slots)
        runs={}
        for m,seq in outputs.items():
            p=seq[i]
            d=p["slots"]
            valid=d!="INVALID"
            keys=set(d) if valid else set()
            match=valid and d==expected
            scores={"quality" if m=="svm" else "token":p["confidence"] if valid else -inf}
            if m=="svm":
                scores["gap"]=r["gap"]
            else:
                scores["agreement"]=r["confidence"] if d==r["slots"] else -inf
            runs[m]=dict(correct=match,valid=valid,slots=d,
              missing=len(set(expected)-keys),extra=len(keys-set(expected)),hits=len(keys&set(expected)),
              scores=scores,universal=item.score(d))
        cases.append(dict(id=g.dialogue_id,turn=g.turn,gold=expected,runs=runs,
            envelope=item.worst_wrong(expected),unknown=set(expected)-set(vocab)))
    return cases


def safe(x):
    return x if isfinite(x) else ("+inf" if x>0 else "-inf")


def frac(n,d):
    return round(n/d,6) if d else None


def general(rows,m):
    hits=missing=extra=good=invalid=partial=multi=multi_good=0
    bad=set()
    unknown=set()
    for r in rows:
        p=r["runs"][m]
        invalid+=int(not p["valid"])
        hits+=p["hits"]
        missing+=p["missing"]
        extra+=p["extra"]
        good+=p["correct"]
        if not p["correct"]:
            bad.add(r["id"])
        if len(r["gold"])>=2:
            multi+=1
            multi_good+=p["correct"]
        partial+=int(p["hits"]>0 and p["missing"]>0 and p["extra"]==0)
        unknown.update(r["unknown"])
    return dict(n=len(rows),correct=good,invalid=invalid,exact=frac(good,len(rows)),
         micro_f1=frac(2*hits,2*hits+missing+extra),hits=hits,missing=missing,extra=extra,
         multi=multi,multi_correct=multi_good,partial_only=partial,wrong_dialogues=len(bad),
         outside_vocab=sorted(unknown))


def calibrate(rows,alpha,m=None,policy=None,unit="dialogue"):
    maxima=defaultdict(lambda:-inf)
    for r in rows:
        k=r["id"] if unit=="dialogue" else (r["id"],r["turn"])
        if m is not None:
            p=r["runs"][m]
            score=p["scores"][policy] if not p["correct"] else -inf
        else:
            score=r["envelope"]
        maxima[k]=max(maxima[k],score)
    return cutoff(maxima.values(),alpha)


def trial(rows,m,q,policy):
    details=[]
    passed=wrong=partial=kept_partial=multi=multi_wrong=0
    seen,bad=set(),set()
    with_cases=Counter()
    for r in rows:
        p=r["runs"][m]
        s=p["universal"] if policy=="envelope" else p["scores"][policy]
        kept=s>q
        require(not kept or p["valid"],"invalid released")
        seen.add(r["id"])
        passed+=kept
        partial_case=p["hits"]>0 and p["missing"]>0 and p["extra"]==0
        partial+=int(partial_case)
        kept_partial+=int(kept and partial_case)
        if kept and len(r["gold"])>=2:
            multi+=1
            multi_wrong+=int(not p["correct"])
        if kept and not p["correct"]:
            wrong+=1
            bad.add(r["id"])
        if kept:
            with_cases[r["id"]]+=1
        details.append(kept)
    return dict(threshold=safe(q),accepted=passed,review=len(rows)-passed,
        coverage=frac(passed,len(rows)),wrong=wrong,error_given_pass=frac(wrong,passed),
        dialogues=len(seen),bad_dialogues=len(bad),dialogue_rate=frac(len(bad),len(seen)),
        any_pass=len(with_cases),partial_accepted=kept_partial,partial_total=partial,
        multi_pass=multi,multi_wrong=multi_wrong),details


def result(names):
    for f,h in json.loads((HERE/"freeze.json").read_bytes())["files"].items():
        require(sha256((ROOT/f).read_bytes()).hexdigest()==h,"frozen source changed "+f)
    cal,ts=load("val",names),load("test",names)
    res={key:{m:general(rows,m) for m in names} for key,rows in [("validation",cal),("test",ts)]}
    res["thresholds"]={}
    trace=[]
    for row in ts:
        trace.append(dict(dialogue_id=row["id"],turn=row["turn"],gold=row["gold"],
            predictions={m:row["runs"][m]["slots"] for m in names},audit={}))
    for a in (".05",".10",".20"):
        key=str(a)
        section={}
        qall=calibrate(cal,a)
        risk={x["id"] for x in ts if x["envelope"]>qall}
        section["any_candidate"]=dict(threshold=safe(qall),bad_dialogues=len(risk),
            dialogue_rate=frac(len(risk),len({x["id"] for x in ts})))
        for m in names:
            for policy in ts[0]["runs"][m]["scores"]:
                for unit in ("dialogue","turn"):
                    q=calibrate(cal,a,m,policy,unit)
                    label=f"{m}_{policy}_{unit}"
                    section[label],dec=trial(ts,m,q,policy)
                    if a==".10":
                        for record,x in zip(trace,dec):
                            record["audit"][label]=x
            label=m+"_universal"
            section[label],dec=trial(ts,m,qall,"envelope")
            require(all(not keep or row["runs"][m]["correct"] or row["envelope"]>qall
                        for keep,row in zip(dec,ts)),"envelope violated")
            if a==".10":
                for record,x in zip(trace,dec):
                    record["audit"][label]=x
        res["thresholds"][key]=section
    return res,trace


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    ap.add_argument("--preliminary",action="store_true")
    args=ap.parse_args()
    names=["svm","q15"] if args.preliminary else list(FOLDERS)
    info,rows=result(names)
    print(json.dumps(info["test"],ensure_ascii=False))
    for k,v in info["thresholds"][".10"].items():
        print(k,"accepted",v.get("accepted"),"wrong",v.get("wrong"),"bad sessions",v["bad_dialogues"])
    if args.preliminary:
        return
    for fname,raw in [("crosswoz.json",json.dumps(info,ensure_ascii=False,sort_keys=True,indent=2)+"\n"),
        ("crosswoz_cases.jsonl","".join(json.dumps(r,ensure_ascii=False,sort_keys=True)+"\n" for r in rows))]:
        f=OUT/fname
        if args.write:
            f.parent.mkdir(exist_ok=True,parents=True)
            f.write_bytes(raw.encode())
        require(f.read_bytes()==raw.encode(),"score drift")
    print("PASS CrossWOZ",len(rows))


if __name__=="__main__":
    main()
