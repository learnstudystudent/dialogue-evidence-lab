"""Post-hoc preservation study. Runs the portable repair on pre-existing X group scores."""
from __future__ import annotations
from hashlib import sha256
from dataclasses import dataclass
import argparse
import json
from time import perf_counter
import numpy as np
from bids import check_lock,HERE,ROOT,inputs,prior,old_eval,verified,ft,Active,Bids,lock
from preserve import repair,solve

FIXED={"REPAIR_PROTOCOL.md":"f1f59f58102b3a4b6e250e12af609884c1507b78de54d004f1f508729ee68bd3",
       "bids.py":"663b98d1a983ab6459a9057befe41f119a4b984a8ffc3649dff9a4e24b09aa55",
       "study.py":"edeeefe291a17b8f846aa7cb1bf98325de26e04f76e40b4215e76078be0ea8bc",
       "whole.py":"138d81c4926b6b6bc5cb019d53f8e12cd6a740936f1b3820d77adf63ed55d85d",
       "results.json":"28ddb2023148070e2ca9c5bd9e254c0caf363ccfeda4a1234ba4888d627431ce"}
METHODS=("keep.strict","keep.touched","keep.cap","keep.both","free.strict","free.cap","free.both")


@dataclass
class Out:
    sentences: frozenset
    complete: frozenset
    spend: int
    extra: int


def process(lib,scores,row):
    selection=row.selections[prior.NAMES.index("X.D")]
    oldcost=row.costs[prior.NAMES.index("X.D")]
    oldpool=row.pools[1]
    named=sorted({p for p,j in oldpool},key=lib.order.get)
    blocks=[]
    compact=[]
    old_whole=set()
    for pid in named:
        costs=[int(lib.index.words[x]) for x in lib.number[pid]]
        n=len(costs)
        seen=[i+1 for i in range(n) if (pid,i) in oldpool]
        orig=[i+1 for i in range(n) if (pid,i) in selection]
        utility=scores[pid]
        blocks.append(dict(id=pid,words=costs,candidate=seen,selected=orig,score=utility))
        compact.append((n,sum(costs),utility,len(seen)==n,len(orig)==n))
        if len(orig)==n:
            old_whole.add(pid)
    obj=dict(paragraphs=blocks,max_sentences=10,max_words=row.limit)
    original=Out(selection,frozenset(old_whole),oldcost,0)
    result={"original":original}
    for tag in METHODS:
        keep,scope=tag.split(".")
        add=scope in ("touched","both")
        use_actual=scope in ("strict","touched")
        k,cap=(len(selection),oldcost) if use_actual else (10,row.limit)
        if keep=="keep":
            got=repair(obj,supplement=add,limits=not use_actual)
            assert got["previous_sentences"]==len(selection) and got["previous_words"]==oldcost
            assert old_whole==set(got["protected"]) and old_whole<=set(got["chosen"])
            docs=frozenset(got["chosen"])
            ns,nw=got["selected_sentences"],got["selected_words"]
        else:
            ix,_,ns,nw=solve(compact,k,cap,supplement=add,keep=False)
            docs=frozenset(named[j] for j in ix)
        chosen=frozenset((p,j) for p in docs for j in range(len(lib.number[p])))
        assert len(chosen)==ns<=k and (cap is None or nw<=cap)
        assert sum(int(lib.index.words[lib.number[p][j]]) for p,j in chosen)==nw
        assert add or chosen<=oldpool
        result[tag]=Out(chosen,docs,nw,len(chosen-oldpool))
    return result


def predict():
    check_lock()
    assert all(lock.digest(HERE/f)==h for f,h in FIXED.items())
    ctx,docs,entries,first,pv,vectors,info=inputs.prepare()
    assert info==json.loads((ROOT/"fresh"/"results.json").read_bytes())["embeddings"]
    trees=prior.load_models()
    cases={}
    sig=sha256()
    t0=perf_counter()
    with ft.threadpool_limits(limits=3,user_api="blas"):
        for through in range(1,8):
            lib=Active(docs,entries,first,pv,through)
            baseline=Bids(lib)
            for key,text in ctx.items():
                if key[1]==1 or (through>1 and key[1]!=through):
                    continue
                stages,_=baseline.score(text,vectors,trees)
                new=prior.feature_sets(lib,text,vectors)[1]
                group=trees[1][0].score(new["x"])
                scores={pid:0 for pid,j in stages[0][-1].pools[1]}
                for (i,j),s in zip(new["rows"],group):
                    pid=lib.keys[new["ids"][i]][0]
                    assert pid==lib.keys[new["ids"][j]][0]
                    scores[pid]+=int(s)
                for budget,(first_choices,expenses,row) in zip(["ten","F"],stages):
                    result=process(lib,scores,row)
                    assert result["free.both"].sentences==first_choices["P.XG"]
                    assert result["free.both"].spend==expenses["P.XG"]
                    label=("static." if through==1 else "rolling.")+budget
                    cases.setdefault(label,{})[key]=result
                    sig.update(json.dumps([label,key,[[m,sorted(a.sentences),a.spend,a.extra]
                                for m,a in result.items()]],separators=(",",":")).encode()+b"\n")
            print("checked repair",through,round(perf_counter()-t0,1),flush=True)
            del lib,baseline
    assert len(cases)==4 and all(len(x)==416 for x in cases.values())
    return cases,sig.hexdigest()


def hit(row,labels):
    by_sentence=any(g<=row.sentences for g in labels)
    by_paragraph=any(p<=row.complete for words,p in labels.values())
    assert by_sentence==by_paragraph
    return int(by_sentence)


def evaluate(answers,gold,ref):
    names=("original",)+METHODS
    cols=["hit","whole","added","dropped","added_turns","sentences","words","extra","extra_turns",
          "sentence_increase","word_increase","sentence_decrease","word_decrease","empty","same_set"]
    values=[]
    groups=[]
    for key in sorted(gold):
        items=answers[key]
        old=items["original"]
        n0=len(old.sentences)
        groups.append(key[0])
        tmp=[]
        for name,row in items.items():
            n=len(row.sentences)
            added=len(row.complete-old.complete)
            lost=len(old.complete-row.complete)
            tmp.append([hit(row,gold[key]),len(row.complete),added,lost,int(added>0),n,row.spend,row.extra,
                        int(row.extra>0),int(n>n0),int(row.spend>old.spend),int(n<n0),
                        int(row.spend<old.spend),int(n==0),int(old.sentences==row.sentences)])
        values.append(tmp)
    a=np.asarray(values,dtype=np.int64)
    assert len(a)==399
    records={m:dict(zip(cols,map(int,z))) for m,z in zip(names,a.sum(axis=0))}
    deltas=a[:,1:,0]-a[:,0,None,0]
    pairs=old_eval.paired(deltas,groups)
    comparison=dict(zip(METHODS,pairs))
    for tag in METHODS:
        row=records[tag]
        if tag.startswith("keep."):
            assert not row["dropped"] and comparison[tag]["loss"]==0
        if tag.endswith((".strict",".touched")):
            assert not row["word_increase"] and not row["sentence_increase"]
        if tag.endswith((".strict",".cap")):
            assert not row["extra"]
    for method,target in [("original","X.D"),("free.both","P.XG")]:
        for metric,item in [("hit","hits"),("sentences","sentence_sum"),("words","word_sum")]:
            assert records[method][metric]==ref[item][target]
    return dict(n=len(gold),dialogs=len(set(groups)),summary=records,versus_original=comparison)


def run():
    rows,commitment=predict()
    print("repair prediction digest",commitment,flush=True)
    ref=json.loads((HERE/"results.json").read_bytes())
    gold=old_eval.truth(verified("dev.json"))
    results={label:evaluate(answers,gold,ref["results"][label]) for label,answers in rows.items()}
    return dict(predeclared=FIXED,prelabel_rounds=416,paired_selection_checks=4*416,
                prediction_sha256=commitment,results=results)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    report=run()
    f=HERE/"repair.json"
    if args.write:
        assert not f.exists()
        f.write_bytes((json.dumps(report,indent=2)+"\n").encode())
    else:
        assert json.loads(f.read_bytes())==report
    for k,v in report["results"].items():
        print(k,{m:rec["hit"] for m,rec in v["summary"].items()},v["versus_original"]["keep.strict"])
    print("PASS")
