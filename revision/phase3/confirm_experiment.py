"""Exploratory user-confirmation simulation on the 120 locked Mandarin prompts.

The UI can ask if a specific field is explicitly assigned and to what number.
A simulated respondent supplies that field's gold binding (or says unassigned).
No live users or real transaction endpoints are involved.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
import json
from .score import read,check,OUT
from engine.marked import dialogue_catalogue
from engine.confirm import minimum_confirmations
from engine.access import minimum_with_budget
from engine.separator import world,separate

MODELS=("q40_compact","q40","q15_compact")
LIMITS=(0,1,2,None)


def settings(x,draft,candidates):
    # Alternatives form an independently recombinable model class. Correlated
    # whole-table hypotheses alone would not satisfy downward closure.
    return {j:tuple(sorted({q.get(j) for q in candidates if type(q) is dict and q.get(j)!=draft.get(j)},
                  key=lambda v:(v is None,v or 0))) for j in sorted(x["names"])}


def closest(x,p,q):
    if p==q:
        return None
    a=world(x["values"],x["parents"],p)
    b=world(x["values"],x["parents"],q)
    w=separate(a,b,[x["target"]])
    return len(w.support) if w is not None else None


def fails(width,k):
    return width is not None and (k is None or width<=k)


def ask(x,draft,menu,fixed,k):
    alts={j:{v:1 for v in vs} for j,vs in menu.items() if j not in fixed and vs}
    future={j:{0:0,1:0} for j in x["names"]}
    cat=dialogue_catalogue(x["values"],x["parents"],draft,[x["target"]],alts,future)
    return (minimum_confirmations(cat) if k is None else minimum_with_budget(cat,k)).fields


def confirm(draft,fields,truth):
    out=draft.copy()
    for i in fields:
        if i in truth:
            out[i]=truth[i]
        else:
            out.pop(i,None)
    return out


def plan_oracle(x,draft,menu,active):
    # Different implementation from the marked graph. Enumerate every combined
    # draft, then call the fixed-pair absolute-assignment theorem.
    widths={}
    count=0
    for vals in product(*[(draft.get(i),)+menu[i] for i in active]):
        count+=1
        candidate=draft.copy()
        changed=set()
        for j,v in zip(active,vals):
            if v!=draft.get(j):
                changed.add(j)
            if v is None:
                candidate.pop(j,None)
            else:
                candidate[j]=v
        distance=closest(x,draft,candidate)
        if distance is not None:
            key=frozenset(changed)
            widths[key]=min(widths.get(key,distance),distance)
    return widths,count


def trial(x,draft,candidates,truth):
    menu=settings(x,draft,candidates)
    active=tuple(j for j in menu if menu[j])
    widths,count=plan_oracle(x,draft,menu,active)
    settings_per_budget={}
    for k in LIMITS:
        fields=ask(x,draft,menu,set(),k)
        harms=[s for s,w in widths.items() if fails(w,k)]
        covers=lambda f: all(s.intersection(f) for s in harms)
        check(covers(fields) and not any(covers(a) for size in range(len(fields))
              for a in combinations(active,size)),"cut does not match fixed-pair oracle")
        # A no-feedback baseline at the exact same number of initial fields.
        scores={j:sum(isinstance(d,dict) and d.get(j)!=draft.get(j) for d in candidates) for j in active}
        vote=tuple(sorted(active,key=lambda j:(-scores[j],j)))[:len(fields)]
        settings_per_budget[k]=(fields,vote)
    # All noninteractive choices and cardinalities above were made without gold.
    inside=all(truth.get(j)==draft.get(j) or truth.get(j) in menu[j] for j in menu)
    per={}
    cache={}
    def measure(chosen):
        key=tuple(sorted(chosen))
        if key not in cache:
            fix=confirm(draft,key,truth)
            cache[key]=(int(fix!=truth),closest(x,fix,truth))
        exact,width=cache[key]
        return dict(wrong_table=exact,wrong_behavior=int(fails(width,k)),questions=len(key))
    for k in LIMITS:
        fields,vote=settings_per_budget[k]
        methods={"none":measure(()),"all_disputed":measure(active),
            "most_disagreement":measure(vote),"one_certificate":measure(fields)}
        ev=[measure(s) for s in combinations(active,len(fields))]
        methods["uniform_expected"]={a:sum(F(z[a],len(ev)) for z in ev) for a in ev[0]}
        asked=set()
        current=draft
        rounds=[]
        batch=fields
        while batch:
            check(not asked.intersection(batch),"repeated question")
            rounds.append(batch)
            asked.update(batch)
            current=confirm(current,batch,truth)
            batch=ask(x,current,menu,asked,k)
        methods["recompute"]=measure(asked)
        if inside:
            check(not methods["recompute"]["wrong_behavior"],"covered truth still differs")
        if inside and all(draft.get(j)==truth.get(j) for j in fields):
            check(not methods["one_certificate"]["wrong_behavior"],"confirmed guarantee failed")
        per[str(k) if k is not None else "all"]=dict(methods=methods,
           rounds=rounds,initial=fields,ranked=vote,respondent_changes=any(
               truth.get(j)!=draft.get(j) for j in fields))
    return dict(in_product=inside,distinct_tables=count,disputed=active,menu=menu,budgets=per)


def summary(rows):
    out={"n":len(rows),"in_product":sum(r["in_product"] for r in rows),
        "alternatives_checked":sum(r["distinct_tables"] for r in rows),
        "budgets":{}}
    for k in ("0","1","2","all"):
        rr=[r["budgets"][k] for r in rows]
        detail={"no_question":sum(not d["initial"] for d in rr),
            "corrected_answers":sum(d["respondent_changes"] for d in rr),
            "multi_round":sum(len(d["rounds"])>1 for d in rr),
            "covered_errors":sum(d["methods"]["recompute"]["wrong_behavior"] for r,d in zip(rows,rr)
                                 if r["in_product"])}
        for m,metrics in rr[0]["methods"].items():
            detail[m]={t:sum(d["methods"][m][t] for d in rr) for t in metrics}
        out["budgets"][k]=detail
    return out


def result():
    X=read("inputs")
    Y=read("gold")
    Q=read("qwen05")
    cases=[json.loads(s) for s in (OUT/"mandarin_cases.jsonl").read_bytes().splitlines()]
    reports={}
    allrows=[]
    for name in MODELS:
        rows=[]
        for c in cases:
            i=c["id"]
            d=c["runs"][name]["draft"]
            y=Y[i]["edits"]
            if type(y) is not dict or type(d) is not dict:
                continue
            other=[c["runs"][m]["draft"] for m in MODELS]+[c["source"],Q[i]["baseline"]]
            r=trial(X[i],d,other,y)
            rows.append(r)
            allrows.append(dict(id=i,nominal=name,**r))
        reports[name]=summary(rows)
    return reports,allrows


def encode(q):
    if isinstance(q,F):
        return round(float(q),7)
    raise TypeError("unsupported type")


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    r,rows=result()
    for name,v in r.items():
        print(name,v["n"],v["in_product"],v["alternatives_checked"])
        for k,d in v["budgets"].items():
            print(k,*[(d[m]["questions"],d[m]["wrong_behavior"],d[m]["wrong_table"])
                   for m in ("none","all_disputed","most_disagreement","one_certificate","recompute")])
    for name,data in [("confirmation.json",json.dumps(r,ensure_ascii=False,indent=2,sort_keys=True,default=encode)+"\n"),
            ("confirmation_cases.jsonl","".join(json.dumps(x,ensure_ascii=False,sort_keys=True,default=encode)+"\n"
                                               for x in rows))]:
        target=OUT/name
        if args.write:
            target.write_bytes(data.encode())
        check(target.read_bytes()==data.encode(),"score drift "+name)
