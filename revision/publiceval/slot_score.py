"""Exploratory feedback simulation. An oracle answers selected binary slot questions."""
import argparse
from collections import defaultdict,Counter
from hashlib import sha256
from math import isfinite,inf
import json
from .data import ROOT,turns
from .score import require,read,FOLDERS,OUT,frac,safe
from .tolerance import order
from engine.coverage import cutoff

SLOTS=ROOT/"experiments"/"slots"
HASHES={"val":"efbb83442879d0669c24760bd65aa2dcd06459574e36796990edb80612cee401",
        "test":"216ff56a72e48e8e8a6746030ae710a42e4dc6a8ac82529f3f91f4938da11244"}


def load_slots(split):
    vocab=tuple(json.loads((FOLDERS["svm"]/"meta.json").read_bytes())["classes"])
    gold=turns(split,labels=True)
    by=read(FOLDERS["svm"],split,[(x.dialogue_id,x.turn) for x in gold])
    b=(SLOTS/(split+".jsonl")).read_bytes()
    require(sha256(b).hexdigest()==HASHES[split],"slot prediction drift")
    slot_scores=list(map(json.loads,b.splitlines()))
    rows=[]
    for row,pred,item in zip(gold,by,slot_scores,strict=True):
        require(row.dialogue_id==item["dialogue_id"] and row.turn==item["turn"],"misaligned")
        target=set(row.slots)
        raw=set(pred["slots"])
        wrong=raw^target
        require(wrong<=set(vocab) and len(item["confidence"])==len(vocab)==55,"unexpected label")
        scores={"gap":dict(zip(vocab,map(abs,pred["logits"]))),
                "learned":dict(zip(vocab,item["confidence"]))}
        require(all(isfinite(x) and 0<=x<=1 for x in item["confidence"]),"invalid confidence")
        rows.append((row.dialogue_id,row.turn,wrong,raw,scores))
    return rows


def evaluate(cal,ts,method,rank):
    maxima=defaultdict(lambda:-inf)
    for key,_,wrong,raw,s in cal:
        maxima[key]=max(maxima[key],max((s[method][j] for j in wrong),default=-inf))
    if rank is None:
        q=cutoff(maxima.values(),.1)
    else:
        q=sorted(maxima.values())[rank-1]
    cnt=Counter()
    before=set()
    after=set()
    picked=[]
    for key,t,wrong,raw,s in ts:
        questions={j for j,v in s[method].items() if v<=q}
        missed=wrong-questions
        cnt["initial_wrong_slots"]+=len(wrong)
        cnt["initial_wrong_turns"]+=bool(wrong)
        cnt["asked_slots"]+=len(questions)
        cnt["asked_turns"]+=int(bool(questions))
        cnt["unnecessary_on_correct_turns"]+=int(bool(questions) and not wrong)
        cnt["single_question"]+=len(questions)==1
        cnt["two_or_three_questions"]+=2<=len(questions)<=3
        cnt["over_three_questions"]+=len(questions)>3
        cnt["asked_wrong_slots"]+=len(wrong&questions)
        cnt["residual_wrong_slots"]+=len(missed)
        cnt["residual_wrong_turns"]+=bool(missed)
        cnt["missed_positive_after"]+=len(missed-raw)
        cnt["false_positive_after"]+=len(missed&raw)
        if wrong:
            before.add(key)
        if missed:
            after.add(key)
        picked.append(dict(dialogue_id=key,turn=t,ask=sorted(questions),remaining_errors=sorted(missed)))
    return dict(threshold=safe(q),users_turns=len(ts),
        n_dialogues=len({t[0] for t in ts}),wrong_before=len(before),wrong_after=len(after),
        avg_questions_per_turn=frac(cnt["asked_slots"],len(ts)),
        no_review=len(ts)-cnt["asked_turns"],**cnt),picked


def result():
    cal=load_slots("val")
    ts=load_slots("test")
    # Family adjustment here concerns only these two prespecified rankings,
    # separate from the original table-level analysis.
    ranks={"marginal":None,"single_95":order(500,.10,.05),"two_95":order(500,.10,.025)}
    results={"ranks":ranks}
    trace=[]
    for m in ("gap","learned"):
        results[m]={}
        for key,k in ranks.items():
            row,case=evaluate(cal,ts,m,k)
            results[m][key]=row
            if m=="learned" and key=="two_95":
                trace=case
    return results,trace


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    r,cases=result()
    print(r["ranks"])
    for m in ("gap","learned"):
        for key,d in r[m].items():
            print(m,key,*[d[k] for k in ("asked_slots","asked_turns","over_three_questions",
             "asked_wrong_slots","residual_wrong_turns","wrong_after")])
    for file,raw in [("slot_confirmation.json",json.dumps(r,sort_keys=True,indent=2,ensure_ascii=False)+"\n"),
            ("slot_confirmation_cases.jsonl","".join(json.dumps(v,ensure_ascii=False,sort_keys=True)+"\n"
                                                    for v in cases))]:
        f=OUT/file
        if args.write:
            f.write_bytes(raw.encode())
        require(f.read_bytes()==raw.encode(),"slot score drift")
