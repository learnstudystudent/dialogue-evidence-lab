"""Paired evaluation of lottery *expectations*. Never simulate a sampled draw."""
from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path
import sys
import argparse

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from pick import lock,CACHE,TAGS,original,sha
from reader_core import normalize


def metric(text,refs,mask,gs,word):
    answer=normalize(text)
    gold=list(map(normalize,refs))
    src=Counter(answer.split())
    assert all(gold)
    def f1(t):
        ref=Counter(t.split())
        return F(2*(src&ref).total(),src.total()+ref.total())
    return tuple(map(F,(max(map(f1,gold)),int(answer in gold),
                        int(any(g<=set(mask) for g in gs)),sum(int(word[i]) for i in mask))))


def evaluate(tag,source,old):
    import numpy as np
    import run_transfer as rt
    corpus,items=original.corpus(tag)
    a,b=[CACHE/f"{tag}.{k}.jsonl" for k in ("actions","answers")]
    assert sha(a)==source["action_hash"] and sha(b)==source["answer_hash"]
    rows=[]
    groups=[]
    points=[]
    diagnostics=[]
    for (d,t,actions,info,opp,rival),(d1,t1,answers) in zip(original.lines(a),original.lines(b),strict=True):
        assert (d,t)==(d1,t1)
        doc,_,_,obj=items[d]
        gs,strict=rt.source.gold(tag,corpus,doc,obj,t)
        if not gs or (tag=="coqa" and not strict):
            continue
        if tag=="quac":
            refs=[r["text"] for r in obj[t]["answers"] if corpus.locate(doc,r,False)]
        else:
            refs=[obj["answers"][t]["input_text"]]
        base,fixed,mix=actions
        denom,raw,det,mixed,it=info
        masks=[base,fixed]+[u for p,u in mix]
        assert len(answers)==len(masks) and 0<=F(mixed)<=det<=raw<=denom
        probs=[F(p) for p,u in mix]
        assert min(probs)>0 and sum(probs)==1
        val=[]
        for m,(pos,_,_,_) in zip(masks,answers):
            text=""
            if pos is not None:
                group,l,r=pos
                s=original.materialize(corpus,m)[group]
                assert 0<=l<r<=len(s)
                text=s[l:r].strip()
                assert text
            val.append(metric(text,refs,m,gs,corpus.index.words))
        exp=tuple(sum(p*v for p,v in zip(probs,col)) for col in zip(*val[2:]))
        row=val[:2]+[exp]
        rows.append([[float(m) for m in v] for v in row])
        groups.append(d)
        points.append([[float(x-y) for x,y in zip(exp,v)] for v in val[:2]])
        diagnostics.append((denom,raw,det,F(mixed),len(mix),it))
    y=np.asarray(rows)
    n=len(rows)
    old_x=old["results"][tag]["models"]["X.D"]
    assert n==old["results"][tag]["n"] and y[:,0,2].sum()==old_x["hits"]
    assert y[:,0,3].sum()==old_x["words"] and y[:,0,1].sum()==old_x["EM_count"]
    assert round(float(y[:,0,0].mean())*100,6)==old_x["F1"]
    valid=[z for z in diagnostics if z[0]]
    names=("joint","minimax","private")
    stats={}
    for j,k in enumerate(names):
        stats[k]=dict(F1=round(100*float(y[:,j,0].mean()),7),EM=round(100*float(y[:,j,1].mean()),7),
            complete_hits=round(float(y[:,j,2].sum()),8),mean_words=round(float(y[:,j,3].mean()),7),
            regret_percent=None if not valid else round(100*sum(float(r[j+1]/F(r[0])) for r in valid)/len(valid),9))
    pairs=np.asarray(points).reshape(n,8)
    ids,ind=np.unique(groups,return_inverse=True)
    acc=np.zeros((len(ids),9))
    np.add.at(acc,ind,np.column_stack((np.ones(n),pairs)))
    rng=np.random.Generator(np.random.PCG64(20261216))
    sample=[]
    for _ in range(100):
        v=acc[rng.integers(len(ids),size=(100,len(ids)))].sum(axis=1)
        sample.append(v[:,1:]/v[:,0:1])
    lim=np.percentile(np.vstack(sample),[1.25,2.5,97.5,98.75],axis=0)
    diff={}
    for i,key in enumerate(names[:2]):
        group={}
        for j,m in enumerate(("F1","EM","hit_pp","words")):
            k=i*4+j
            d=pairs[:,k]
            scale=1 if j==3 else 100
            u,v,w,t=map(lambda x:round(float(x*scale),7),lim[:,k])
            group[m]=dict(delta=round(float(d.mean()*scale),7),ci95=[v,w],ci975=[u,t],
                          positive=int((d>0).sum()),negative=int((d<0).sum()),equal=int((d==0).sum()))
        diff["private minus "+key]=group
    zero=np.array([r[0]>0 and r[1]==0 for r in diagnostics])
    return dict(n=n,dialogs=len(ids),models=stats,paired=diff,
        risk_defined=len(valid),strict_private_benefit=sum(r[3]<r[2] for r in valid),
        positive_mixed=sum(r[3]>0 for r in valid),
        joint_zero=dict(n=int(zero.sum()),missed=int((1-y[zero,0,2]).sum()),
                        imperfect_answer=int((1-y[zero,0,1]).sum())),
        mixed_support=dict(sorted(Counter(str(r[4]) for r in diagnostics).items())),
        main_lower_positive=diff["private minus minimax"]["F1"]["ci975"][0]>0)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser=argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    args=parser.parse_args()
    seal,old=lock()
    metadata=json.loads((CACHE/"reading.json").read_bytes())
    assert set(metadata)==set(TAGS) and all(m["lock"]==seal for m in metadata.values())
    report=dict(metadata=metadata,results={k:evaluate(k,metadata[k],old) for k in TAGS})
    path=HERE/"results.json"
    if args.record:
        with path.open("xb") as f:
            f.write((json.dumps(report,indent=2)+"\n").encode())
    else:
        assert report==json.loads(path.read_bytes())
    for tag,rec in report["results"].items():
        print(tag,rec["models"],rec["paired"]["private minus minimax"]["F1"])
    print("PASS",sha(path))
