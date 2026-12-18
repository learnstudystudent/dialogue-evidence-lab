"""Freeze retrieval, run the same extractive reader, then score jointly."""
from __future__ import annotations

from pathlib import Path
import argparse
import json
import os
import sys
import time
from hashlib import sha256

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from reader_core import (TAGS,NAMES,ROOT,CACHE,sha,encode,materialize,load_model,
                         read_batch,metrics,normalize)
from lock import verify

def lines(p):
    with p.open("rb") as f:
        for line in f:
            yield json.loads(line)


def selections(tag):
    from threadpoolctl import threadpool_limits
    import run_transfer as transfer
    start=time.perf_counter()
    models=[[transfer.Ensemble(transfer.TREES/f"{m}_{s}.npz") for s in "gi"]
            for m in ("lexical","fusion")]
    corpus,items,passages,qv,keys,sig=transfer.prepare(tag,False,"cuda")
    ref=json.loads((ROOT/f"fusion_transfer/{tag}.json").read_bytes())
    assert sig==ref["embeddings"]
    path=CACHE/f"{tag}.picks.jsonl"
    part=path.with_suffix(".part")
    n=0
    with threadpool_limits(limits=3,user_api="blas"),part.open("wb") as stream:
        for d,(_,qs,past,_) in enumerate(items):
            for t,z in transfer.visible(tag,corpus,qs,past,keys,qv,passages):
                pred,words,_=transfer.answer(z,corpus.index,models)
                selected=[sorted(map(int,pred[1][transfer.NAMES.index(k)])) for k in NAMES]
                costs=[sum(int(corpus.index.words[i]) for i in row) for row in selected]
                assert max(costs)==costs[-1] and all(len(row)<=10 for row in selected)
                stream.write(encode([d,t,selected]))
                n+=1
            if (d+1)%200==0:
                print("selected",tag,d+1,n,round(time.perf_counter()-start,1),flush=True)
    assert n==sum(len(qs)-1 for _,qs,_,_ in items)
    os.replace(part,path)
    corpus.lookup.cache_clear()
    return dict(nonfirst=n,sha256=sha(path))


def corpus(tag):
    import run_transfer as transfer
    docs,head,items=transfer.source.read(tag)
    return transfer.source.Corpus(docs,head),items


def predictions(tag,engine,pick):
    corp,items=corpus(tag)
    picks=CACHE/f"{tag}.picks.jsonl"
    assert sha(picks)==pick["sha256"]
    path=CACHE/f"{tag}.answers.jsonl"
    part=path.with_suffix(".part")
    n=unique=windows=0
    start=time.perf_counter()
    data=list(lines(picks))
    assert len(data)==pick["nonfirst"]
    with part.open("wb") as stream:
        for offset in range(0,len(data),128):
            jobs=[]
            back=[]
            for d,t,masks in data[offset:offset+128]:
                lookup={}
                for ids in masks:
                    key=tuple(ids)
                    if key not in lookup:
                        lookup[key]=len(jobs)
                        jobs.append((items[d][1][t],materialize(corp,ids)))
                back.append((d,t,[lookup[tuple(ids)] for ids in masks]))
            rows=read_batch(engine,jobs)
            for d,t,where in back:
                stream.write(encode([d,t,[rows[i] for i in where]]))
            unique+=len(jobs)
            windows+=sum(v[1] for v in rows)
            n+=len(back)
            if offset%1024==0 or n==len(data):
                print("read",tag,n,unique,windows,round(time.perf_counter()-start,1),flush=True)
    os.replace(part,path)
    return dict(sha256=sha(path),nonfirst=n,distinct_contexts=unique,windows=windows)


def summaries(rows):
    import numpy as np
    groups=np.array([r[0] for r in rows])
    hit=np.array([r[1] for r in rows],int)
    words=np.array([r[2] for r in rows],int)
    score=np.array([r[3] for r in rows],float)
    diag=np.array([r[4] for r in rows],int)
    n=len(rows)
    assert (score>=0).all() and (score<=1).all()
    info={}
    for j,name in enumerate(NAMES):
        a=diag[:,j].sum(axis=0)
        info[name]=dict(hits=int(hit[:,j].sum()),words=int(words[:,j].sum()),
            F1=round(100*float(score[:,j,0].mean()),6),
            EM=round(100*float(score[:,j,1].mean()),6),EM_count=int(score[:,j,1].sum()),
            windows=int(a[0]),questions_cut=int(a[1]),input_tokens=int(a[2]),
            empty=int(a[3]),long_context=int(a[4]))
    i=NAMES.index("X.D")
    pairs=[(i,NAMES.index(x)) for x in ("O.D","X.I","F")]
    diff=np.concatenate([score[:,i]-score[:,j] for i,j in pairs],axis=1)
    ds,indices=np.unique(groups,return_inverse=True)
    by_dialog=np.zeros((len(ds),diff.shape[1]+1),float)
    np.add.at(by_dialog,indices,np.column_stack((np.ones(n),diff)))
    rng=np.random.Generator(np.random.PCG64(20261216))
    boot=[]
    for _ in range(100):
        use=rng.integers(len(ds),size=(100,len(ds)))
        v=by_dialog[use].sum(axis=1)
        boot.append(100*v[:,1:]/v[:,0:1])
    dist=np.concatenate(boot,axis=0)
    ci=np.percentile(dist,[1.25,2.5,97.5,98.75],axis=0)
    report={}
    for p,(i,j) in enumerate(pairs):
        group={}
        for f,name in enumerate(("F1","EM")):
            k=2*p+f
            d=diff[:,k]
            a,b,c,e=[round(float(x),6) for x in ci[:,k]]
            group[name]=dict(delta=round(float(100*d.mean()),6),ci95=[b,c],ci975=[a,e],
                win=int((d>0).sum()),loss=int((d<0).sum()),tie=int((d==0).sum()))
        partition={}
        for x,y,label in [(1,1,"both"),(1,0,"new_only"),(0,1,"old_only"),(0,0,"neither")]:
            flag=(hit[:,i]==x)&(hit[:,j]==y)
            d=diff[flag,2*p]
            partition[label]=dict(n=len(d),F1_contribution=round(float(100*d.sum()/n),6))
        group["coverage"]=partition
        report[NAMES[i]+" minus "+NAMES[j]]=group
    return dict(n=n,dialogs=len(ds),models=info,paired=report,
                confirm_lower_positive=report["X.D minus O.D"]["F1"]["ci975"][0]>0)


def score_all(tag,record):
    import run_transfer as transfer
    corp,items=corpus(tag)
    a=CACHE/f"{tag}.picks.jsonl"
    b=CACHE/f"{tag}.answers.jsonl"
    assert sha(a)==record["selection"][tag]["sha256"] and sha(b)==record["answers"][tag]["sha256"]
    ids=[(d,t) for d,(_,qs,_,_) in enumerate(items) for t in range(1,len(qs))]
    rows=[]
    for key,(d,t,masks),(d2,t2,pred) in zip(ids,lines(a),lines(b),strict=True):
        assert (d,t)==key==(d2,t2) and len(masks)==len(pred)==len(NAMES)
        doc,_,_,obj=items[d]
        gs,strict=transfer.source.gold(tag,corp,doc,obj,t)
        if not gs or (tag=="coqa" and not strict):
            continue
        if tag=="quac":
            refs=[r["text"] for r in obj[t]["answers"] if corp.locate(doc,r,False)]
        else:
            refs=[obj["answers"][t]["input_text"]]
            assert all(normalize(r[t]["input_text"])==normalize(refs[0])
                       for r in obj["additional_answers"].values())
        h,w,s,c=[],[],[],[]
        for mask,(pos,windows,cut,tokens) in zip(masks,pred):
            text=""
            if pos is not None:
                r,lo,hi=pos
                body=materialize(corp,mask)[r]
                assert 0<=lo<hi<=len(body)
                text=body[lo:hi].strip()
                assert text
            h.append(any(g<=set(mask) for g in gs))
            w.append(sum(int(corp.index.words[i]) for i in mask))
            s.append(metrics(text,refs))
            c.append([windows,cut,tokens,int(not text),int(windows>1)])
        assert max(w)==w[-1]
        rows.append((d,h,w,s,c))
    obj=summaries(rows)
    key="strict" if tag=="coqa" else "all"
    old=json.loads((ROOT/f"fusion_transfer/{tag}.json").read_bytes())[key]
    assert obj["n"]==old["n"] and obj["dialogs"]==old["dialogs"]
    for name,row in obj["models"].items():
        assert row["hits"]==old["cap_F_words"]["hits"][name]
        assert row["words"]==old["cap_F_words"]["word_sum"][name]
    return obj


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--device",default="cuda",choices=("cpu","cuda"))
    parser.add_argument("--write",action="store_true",help="record initial results; defaults to comparison")
    parser.add_argument("--step",choices=("all","pick","reader","score"),default="all")
    args=parser.parse_args()
    seal=verify()
    p=CACHE/"choices.json"
    a=CACHE/"reading.json"
    if args.step in ("pick","all"):
        first=dict(lock_sha256=seal,selection={tag:selections(tag) for tag in TAGS})
        p.write_bytes(encode(first))
        if args.step=="pick":
            return
    first=json.loads(p.read_bytes())
    assert first["lock_sha256"]==seal
    if args.step in ("reader","all"):
        engine=load_model(args.device)
        ans={tag:predictions(tag,engine,first["selection"][tag]) for tag in TAGS}
        a.write_bytes(encode(dict(**first,answers=ans,environment=engine[-1])))
        del engine
        if args.step=="reader":
            return
    report=json.loads(a.read_bytes())
    assert first=={k:report[k] for k in first} and verify()==seal
    scores={tag:score_all(tag,report) for tag in TAGS}
    report["results"]=scores
    for tag,v in scores.items():
        print(tag,v["n"],v["paired"]["X.D minus O.D"]["F1"],flush=True)
    dst=HERE/"results.json"
    if args.write:
        if dst.exists():
            raise FileExistsError("Initial report exists. Run without --write to compare.")
        dst.write_bytes((json.dumps(report,indent=2)+"\n").encode())
    else:
        assert report==json.loads(dst.read_bytes()),"environment or results differ from snapshot"
    print("PASS",sha(dst))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions.")
    main()
