"""Independent coverage, ranking, and stronger paired controls for the local E5 study."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

import numpy as np
from threadpoolctl import threadpool_limits

from dense_rank import CENTER_NAMES, get_rankings
from encoder import Encoder
from vectors import HERE, digest, load, matrices

DECISION=HERE.parent/"decision"
BASE=("BM.B.raw","BM.B.W","BM.B.F3","BM.B.L3","BM.B.F10","BM.B.F5")
LOCAL=BASE+("H.B.F3","H.B.F5")
NAMES=LOCAL+("held_out.D","held_out.I","pooled.D","pooled.I")
PAIRS=(("H.B.F3","BM.B.F3"),("H.B.F3","BM.B.F5"),("H.B.F5","BM.B.F5"),
       ("H.B.F5","H.B.F3"))+tuple((k,"H.B.F5") for k in NAMES[len(LOCAL):])


def verify_encoder(passages,queries,mat):
    engine=Encoder()
    torch=engine.torch
    report={}
    for k,texts,prefix in (("passages",passages,"passage: "),("utterances",queries.utterances,"query: ")):
        check=np.arange(0,len(texts),max(1,len(texts)//31))[:31]
        batch=engine.tokenizer([prefix+texts[i] for i in check],padding=True,truncation=True,
                               max_length=512,return_tensors="pt").to(engine.device)
        with torch.inference_mode():
            out=engine.model(**batch).last_hidden_state
            mask=batch["attention_mask"].unsqueeze(2)
            mean=(mask*out).sum(1)/mask.sum(1)
            vec=(mean/mean.norm(dim=1,keepdim=True)).cpu().numpy()
        diff=float(np.max(np.abs(vec-mat[k][check])))
        assert diff<2e-5
        report[k]={"checked":len(check),"max_absolute_error":diff}
    return report


def verify_ranks(index,queries,mat,top,scores):
    docs=mat["passages"].astype(np.float64)
    voices=mat["utterances"].astype(np.float64)
    sample=sorted(set(range(0,len(queries.prefixes),73))|{len(queries.prefixes)-1})
    identity=np.arange(index.n)
    worst=0.
    with threadpool_limits(limits=4,user_api="blas"):
        for n in sample:
            _,_,uids=queries.prefixes[n]
            per_utterance=voices[list(uids)]@docs.T
            sb=np.zeros(index.n)
            eb=np.zeros(index.n)
            for age,u in enumerate(uids[::-1]):
                sb+=index.score(queries.utterances[u])/(2.**age)
                eb+=per_utterance[-age-1]/(2.**age)
            sources=[index.score(queries.utterances[uids[-1]]),sb,per_utterance[-1],eb,
                     docs@mat["concatenations"][n].astype(np.float64)]
            reciprocal=[]
            for j in range(8):
                if j>=5:
                    l,r=((0,2),(1,3),(1,4))[j-5]
                    sources.append(1/(60+reciprocal[l])+1/(60+reciprocal[r]))
                s=sources[j]
                order=np.lexsort((identity,-np.around(s,10)))
                reciprocal.append(np.argsort(order)+1)
                assert np.array_equal(order[:20],top[n,j])
                worst=max(worst,float(np.max(np.abs(scores[n,j]-s[order[:20]]))))
    assert worst<1e-9
    return {"prefixes":len(sample),"centers_each":8,"max_absolute_score_error":worst}


def paired(y,ids):
    aggregate=np.zeros((len(set(ids)),y.shape[1]+1),np.int64)
    np.add.at(aggregate,ids,np.column_stack([np.ones(len(ids),int),y]))
    rng=np.random.Generator(np.random.PCG64(20261216))
    freq=[]
    for _ in range(100):
        draw=rng.integers(0,len(aggregate),(100,len(aggregate)))
        block=aggregate[draw].sum(axis=1)
        freq.append(block[:,1:]*100/block[:,[0]])
    return np.quantile(np.vstack(freq),[.025,.975],axis=0).T.round(6)


def independent_windows(index,ranks):
    options={"raw":[0],"F3":[0,1,2],"W":[0,-1,1],"L3":[0,-1,-2],
             "F5":range(5),"F10":range(10)}
    proposals=[]
    for name in LOCAL:
        center,variant=name.rsplit(".",1)
        candidate=[]
        for idx in ranks[CENTER_NAMES.index(center)]:
            seq=index.docs[index.doc[idx]]
            base=int(index.pos[idx])
            for delta in options[variant]:
                j=base+delta
                if 0<=j<len(seq) and seq[j] not in candidate:
                    candidate.append(seq[j])
        assert len(candidate)>=10
        proposals.append(candidate[:10])
    limit=int(index.words[proposals[2]].sum())
    constrained=[]
    for row in proposals:
        picked=[]
        for candidate in row:
            if sum(int(index.words[x]) for x in picked)+int(index.words[candidate])<=limit:
                picked.append(candidate)
        constrained.append(picked)
    return proposals+constrained


def matched(index,dialogs,queries,top):
    rank_id={(d,i):n for n,(d,i,_) in enumerate(queries.prefixes)}
    meta,local,expense=[],[],[]
    doc_ids={}
    for d,(domain,turns) in enumerate(dialogs):
        past=None
        previous=False
        for i,t in enumerate(turns):
            if t["role"]=="user":
                candidate=independent_windows(index,top[rank_id[d,i]])
                continue
            gold={index.ids[(domain,r["doc_id"],r["id_sp"])] for r in t["references"]}
            docs=tuple(sorted({int(index.doc[x]) for x in gold}))
            if previous and i>0 and turns[i-1]["role"]=="user" and gold:
                local.append([int(gold.issubset(row)) for row in candidate])
                expense.append([sum(int(index.words[x]) for x in row) for row in candidate])
                meta.append([d+1,doc_ids.setdefault(docs,len(doc_ids)),
                             -1 if past is None else int(not set(docs).isdisjoint(past)),len(gold),
                             expense[-1][2]])
            if docs:
                past=docs
            previous=True
    meta=np.asarray(meta)
    local=np.asarray(local)
    expense=np.asarray(expense)
    assert len(meta)==3766
    arrays={"base":[],"costs":[],"meta":[],"held_out":[],"pooled":[]}
    for i in range(4):
        with np.load(DECISION/f".cache/validation_{i}.npz",allow_pickle=False) as data:
            for key in ("base","costs","meta"):
                arrays[key].append(data[key])
        for group,tag in (("held_out",i),("pooled","all")):
            with np.load(DECISION/f".cache/decoded_{tag}_{i}.npz",allow_pickle=False) as data:
                assert (data["spend"][:,4:]<=arrays["meta"][-1][:,[6]]).all()
                arrays[group].append(data["y"])
    arrays={key:np.concatenate(value) for key,value in arrays.items()}
    assert np.array_equal(meta,arrays["meta"][:,[0,1,2,3,6]])
    for first in (0,len(LOCAL)):
        check=slice(first,first+len(BASE))
        assert np.array_equal(local[:,check],arrays["base"][:,check])
        assert np.array_equal(expense[:,check],arrays["costs"][:,check])
    return local,meta[:,0]-1,arrays


def review(local,clusters,arrays,official):
    other=json.loads((DECISION/"results.json").read_text(encoding="utf8"))
    results={}
    for i,budget in enumerate(("ten","cap_F_words")):
        first=i*len(LOCAL)
        y=np.column_stack([local[:,first:first+len(LOCAL)],arrays["held_out"][:,4*i:4*i+2],
                           arrays["pooled"][:,4*i:4*i+2]])
        totals={name:int(y[:,k].sum()) for k,name in enumerate(NAMES)}
        for name,value in totals.items():
            if name in LOCAL:
                assert value==official[budget]["metrics"][name]["complete"]
            else:
                regime,model=name.split(".")
                assert value==other[regime][budget]["hits"][model]
        diffs=np.column_stack([y[:,NAMES.index(x)]-y[:,NAMES.index(z)] for x,z in PAIRS])
        ci=paired(diffs,clusters)
        table={}
        for j,(left,right) in enumerate(PAIRS):
            delta=diffs[:,j]
            entry={"win":int((delta>0).sum()),"loss":int((delta<0).sum()),"net":int(delta.sum()),
                   "difference_pp":round(100*int(delta.sum())/len(delta),6),"ci95_pp":ci[j].tolist()}
            if not j:
                assert entry==official[budget]["metrics"]["H.B.F3"]["vs_BM_B_F3"]
            table[left+"_vs_"+right]=entry
        results[budget]={"complete":totals, "contrasts":table}
    return results


def main():
    if not __debug__:
        raise RuntimeError("Keep all checks enabled.")
    parser=argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    index,passages,dialogs,q=load()
    mat,info=matrices(passages,q)
    top,scores=get_rankings(index,q,mat,info,cached=True)
    summary={"main_sha256_lf":digest(HERE/"results.json"),
             "decision_sha256_lf":digest(DECISION/"results.json"),
             "audit_sha256_lf":digest(Path(__file__)),
             "encoder":verify_encoder(passages,q,mat),
             "ranking":verify_ranks(index,q,mat,top,scores)}
    print(summary,flush=True)
    summary.update(review(*matched(index,dialogs,q,top),
                          json.loads((HERE/"results.json").read_text(encoding="utf8"))))
    encoded=json.dumps(summary,indent=2)+"\n"
    path=HERE/"audit.json"
    if args.check:
        assert encoded==path.read_text(encoding="utf8")
        print("All supplementary checks match.")
    else:
        path.write_text(encoded,encoding="utf8",newline="\n")
        print("Supplementary checks passed.")


if __name__=="__main__":
    main()
