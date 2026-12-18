"""Evaluate fixed all-corpus retrieval outputs against hidden labels only after inference."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json

import numpy as np
from threadpoolctl import threadpool_limits

from dense_rank import CENTER_NAMES, get_rankings
from vectors import HERE, PROTOCOL_SHA, digest, load, matrices, md

OFFSETS={"raw":(0,), "W":(0,-1,1), "F3":(0,1,2), "F5":tuple(range(5)),
         "L3":(0,-1,-2), "F10":tuple(range(10))}
NAMES=tuple(f"{center}.{window}" for center in CENTER_NAMES for window in OFFSETS)
BASE="BM.B.F3"
PRIMARY="H.B.F3"
POS={key:i for i,key in enumerate(NAMES)}
AUXILIARY=(("E.B.F3","E.B.W"),("E.B.F5","E.B.F3"),("H.B.F3","E.B.F3"),
           ("H.B.F3","H.B.W"),("E.B.F3","E.C.F3"),("E.B.F3","E.A.F3"),
           ("E.B.F3","E.B.raw"),("H.C.F3","E.C.F3"))
REPEATS=10000


def decisions(index, top):
    """Deterministic choices for every user prefix, with no access to gold or dialog metadata."""
    count=len(NAMES)
    selected=np.full((len(top),2*count,10),-1,dtype=np.int32)
    for n,ranks in enumerate(top):
        data=[index.expand(rank,window) for rank in ranks.tolist() for window in OFFSETS.values()]
        selected[n,:count]=data
        limit=sum(int(index.words[i]) for i in data[POS[BASE]])
        for j,ids in enumerate(data):
            keep=md.clip(ids,index.words,limit)
            selected[n,count+j,:len(keep)]=keep
    assert (selected[:,:count]>=0).all()
    assert np.array_equal(selected[:,POS[BASE]],selected[:,count+POS[BASE]])
    costs=np.r_[index.words,0][selected].sum(axis=2)
    assert (costs[:,count:]<=costs[:,[POS[BASE]]]).all()
    assert np.all((selected>=-1)&(selected<index.n))
    return selected,costs


def score(index,dialogs,queries,selected,costs):
    lookup={(d,i):n for n,(d,i,_) in enumerate(queries.prefixes)}
    assert len(lookup)==len(queries.prefixes)
    document_ids={}
    rows=[]
    matched=[]
    excluded=Counter()
    for d,(domain,turns) in enumerate(dialogs):
        seen=False
        prev=None
        for i,turn in enumerate(turns):
            assert turn["turn_id"]==i+1
            if turn["role"]=="user":
                continue
            assert turn["role"]=="agent"
            refs={index.ids[domain,r["doc_id"],r["id_sp"]] for r in turn["references"]}
            sources=tuple(sorted({int(index.doc[s]) for s in refs}))
            if not seen:
                excluded["first_agent"]+=1
            elif (d,i-1) not in lookup:
                excluded["not_after_user"]+=1
            elif not refs:
                excluded["no_reference"]+=1
            else:
                j=lookup[d,i-1]
                overlap=-1 if prev is None else int(bool(prev.intersection(sources)))
                group=document_ids.setdefault(sources,len(document_ids))
                fold=sorted({x[0] for x in dialogs}).index(domain)
                rows.append((j,d,group,fold,len(refs),overlap))
                hits=sum((selected[j]==s).any(axis=1) for s in refs)
                matched.append(hits)
            if refs:
                prev=set(sources)
            seen=True
    metadata=np.asarray(rows,dtype=np.int64)
    order=metadata[:,0]
    assert len(metadata)==len(set(order))==3766
    assert len(set(metadata[:,1]))==661 and np.all(np.diff(order)>0)
    covered=np.asarray(matched,dtype=np.int16)
    full=(covered==metadata[:,[4]]).astype(np.int16)
    partial=(covered>0).astype(np.int16)
    assert (full<=partial).all()
    assert (full[:,len(NAMES):]<=full[:,:len(NAMES)]).all()
    expected={"BM.B.raw":310,"BM.B.W":810,"BM.B.F3":963,"BM.B.L3":458}
    for key,hits in expected.items():
        assert full[:,POS[key]].sum()==hits, key
    return metadata,full,partial,costs[order],(selected[order]>=0).sum(axis=2),dict(excluded)


def bootstrap(difference,clusters):
    """Resample clusters jointly; weight each draw by its total count of eligible turns."""
    unique,ids=np.unique(clusters,return_inverse=True)
    ids=ids.ravel()
    k=len(unique)
    agg=np.zeros((k,difference.shape[1]+1),dtype=np.float64)
    agg[:,0]=np.bincount(ids)
    np.add.at(agg[:,1:],ids,difference)
    rng=np.random.Generator(np.random.PCG64(20261216))
    ratios=[]
    with threadpool_limits(limits=2,user_api="blas"):
        for first in range(0,REPEATS,256):
            n=min(256,REPEATS-first)
            pick=rng.integers(0,k,size=(n,k))
            freq=np.bincount((pick+np.arange(n)[:,None]*k).ravel(),minlength=n*k).reshape(n,k)
            result=freq.astype(float)@agg
            ratios.append(100*result[:,1:]/result[:,[0]])
    return np.percentile(np.concatenate(ratios),[2.5,97.5],axis=0).T.round(6).tolist()


def contrast(delta,ci):
    wins=int((delta>0).sum())
    losses=int((delta<0).sum())
    assert wins-losses==int(delta.sum())
    return {"win":wins,"loss":losses,"net":wins-losses,
            "difference_pp":round(100*(wins-losses)/len(delta),6),"ci95_pp":ci}


def summarize(metadata,full,partial,words,sizes,domains):
    ref=full[:,[POS[BASE]]]
    diffs=np.column_stack([full-ref]+[full[:,POS[x]]-full[:,POS[y]] for x,y in AUXILIARY])
    ci=bootstrap(diffs,metadata[:,1])
    doc_ci=bootstrap(diffs[:,[POS[PRIMARY]]],metadata[:,2])[0]
    n=len(full)
    metrics={}
    for j,name in enumerate(NAMES):
        hits=int(full[:,j].sum())
        metrics[name]={
            "complete":hits,"complete_pct":round(100*hits/n,6),
            "any":int(partial[:,j].sum()),"mean_words":round(float(words[:,j].mean()),6),
            "mean_segments":round(float(sizes[:,j].mean()),6),
            "vs_BM_B_F3":contrast(diffs[:,j],ci[j])}
    extra={}
    for i,(x,y) in enumerate(AUXILIARY,len(NAMES)):
        extra[x+"_vs_"+y]=contrast(diffs[:,i],ci[i])
    slices={name:metadata[:,3]==i for i,name in enumerate(domains)}
    slices.update(single=metadata[:,4]==1,multiple=metadata[:,4]>1,
                  same_doc=metadata[:,5]==1,switched_doc=metadata[:,5]==0,
                  no_previous_doc=metadata[:,5]==-1)
    split={}
    for key,mask in slices.items():
        split[key]={"n":int(mask.sum()),
                    "complete":dict(zip(NAMES,map(int,full[mask].sum(axis=0))))}
    for partition in (domains,("single","multiple"),("same_doc","switched_doc","no_previous_doc")):
        assert sum(split[tag]["n"] for tag in partition)==n
        assert all(sum(split[tag]["complete"][name] for tag in partition)==metrics[name]["complete"]
                   for name in NAMES)
    return {"metrics":metrics,"paired":extra,"by_group":split,
            "H_B_F3_vs_BM_B_F3_docset_ci95_pp":doc_ci}


def study(args):
    index,passages,dialogs,queries=load()
    mat,manifest=matrices(passages,queries)
    top,scores=get_rankings(index,queries,mat,manifest,args.cached_ranks)
    selected,costs=decisions(index,top)
    meta,whole,any_hit,budget,lengths,excluded=score(index,dialogs,queries,selected,costs)
    domains=sorted({domain for domain,_ in dialogs})
    out={"source_url":md.URL,"source_doc_sha256":md.MEMBERS["doc"][1],
         "source_validation_sha256":md.MEMBERS["dial_validation"][1],
         "protocol_sha256_lf":PROTOCOL_SHA, "vectors":manifest,
         "script_sha256_lf":{k:digest(HERE/k) for k in (
             "fetch.py","encoder.py","vectors.py","dense_rank.py","dense_eval.py")},
         "retrieval_sha256_lf":digest(md.__file__),
         "ranking_ids_sha256":hashlib.sha256(top.tobytes()).hexdigest(),
         "seed":20261216,"repetitions":REPEATS,
         "selection":{"corpus_size":index.n,"documents":len(index.docs),
                      "dialogues_before_filter":len(dialogs),"dialogues":len(set(meta[:,1])),
                      "docset_clusters":len(set(meta[:,2])),"all_user_prefixes":len(queries.prefixes),
                      "included":len(meta),"excluded_agent_turns":excluded,
                      "over_ten_gold":int((meta[:,4]>10).sum()),"domains":domains}}
    for i,label in enumerate(("ten","cap_F_words")):
        span=slice(i*len(NAMES),(i+1)*len(NAMES))
        result=summarize(meta,whole[:,span],any_hit[:,span],budget[:,span],lengths[:,span],domains)
        out[label]=result
        print(label, {k:result["metrics"][k]["complete"] for k in (
            BASE,PRIMARY,"E.A.F3","E.B.F3","E.C.F3","H.C.F3")},flush=True)
        print(label,PRIMARY,result["metrics"][PRIMARY],flush=True)
    return out


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Keep all checks enabled.")
    p=argparse.ArgumentParser()
    p.add_argument("--cached-ranks",action="store_true",help="Read verified local matrix instead of reranking.")
    p.add_argument("--check",action="store_true",help="Verify without changing the published aggregates.")
    args=p.parse_args()
    encoded=json.dumps(study(args),indent=2,ensure_ascii=False)+"\n"
    path=HERE/"results.json"
    if args.check:
        assert path.read_text(encoding="utf-8")==encoded
        print("Aggregate E5 results exactly reproduced.")
    else:
        path.write_text(encoded,encoding="utf-8",newline="\n")
