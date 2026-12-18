"""Paired strict holdout checks against the independently saved lexical comparator."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path

import numpy as np

from build_inductive import CACHE,FUSION,STRICT,HERE,PROTOCOL,checked,encoder,read,md
from evaluate import ci_table

METHODS=("D","I","M","G")
NAMES=tuple(f"{arm}.{m}" for arm in ("O","X") for m in METHODS)
PAIRS=(("X.D","O.D"),("X.I","O.I"),("X.M","O.M"),("X.G","O.G"),
       ("X.D","X.I"),("X.D","X.M"),("X.D","X.G"),("O.D","O.I"))
POS={name:k for k,name in enumerate(NAMES)}


def verify_fold(held,domain,domains,expected):
    data=read(CACHE/f"source_{held}.json")
    fit=read(CACHE/f"fit_{held}.json")
    assert data["held_out"]==fit["held_out"]==domain
    assert fit["source_folds"]==[k for k in range(4) if k!=held]
    assert set(data["source_turns"])==set(domains)-{domain}
    assert data["index_size"]==expected["index_size"]<35659
    assert data["source_turns"]==expected["source_turns"]
    for k,root,report in (("X",CACHE,fit),("O",STRICT/".cache",expected)):
        for task in ("g","i"):
            pred=np.load(root/f"score_{held}_{task}.npy",allow_pickle=False)
            assert sha256(pred.astype("<i8").tobytes()).hexdigest()==report[task]["score_sha256"]
    for task in ("g","i"):
        y=[]
        for f in fit["source_folds"]:
            with np.load(CACHE/f"exclude_{held}_train_{f}.npz",allow_pickle=False) as src:
                y.append(src[task+"y"])
        y=np.concatenate(y)
        assert len(y)==fit[task]["samples"] and int(y.sum())==fit[task]["positive"]
        assert sha256(y.tobytes()).hexdigest()==fit[task]["label_sha256"]
        for metric in ("n","positive"):
            assert sum(m[task][metric] for m in data["sparse_checks"].values())==expected[task][metric]
    return {"training":data, "fitted":fit}


def collect():
    reference=read(STRICT/"results.json")
    domains=sorted(reference["folds"])
    meta={"O":[],"X":[]}
    outputs={k:[] for k in ("hits","words","segments")}
    support=[]
    domain_ids=[]
    logs={}
    for f,domain in enumerate(domains):
        logs[domain]=verify_fold(f,domain,domains,reference["folds"][domain])
        for arm,key in (("O","S"),("X","X")):
            with np.load(FUSION/f".cache/validation_{f}_{key}.npz",allow_pickle=False) as z:
                m=z["meta"]
                assert np.array_equal(m[:,6],z["costs"][:,2])
                meta[arm].append(m)
                if arm=="O":
                    support.append(z["base"])
                    domain_ids.extend([f]*len(m))
                else:
                    assert np.array_equal(support[-1],z["base"])
        with np.load(CACHE/f"predictions_{f}.npz",allow_pickle=False) as data:
            for key in outputs:
                arr=np.stack([data["O_"+key], data["X_"+key]],axis=1)
                assert arr.shape==(len(meta["X"][-1]),2,8)
                outputs[key].append(arr)
    output={k:np.concatenate(v) for k,v in outputs.items()}
    small,wide=(np.concatenate(meta[k]) for k in ("O","X"))
    assert np.array_equal(small[:,[0,1,2,3,5,6,9]],wide[:,[0,1,2,3,5,6,9]])
    assert (small[:,[4,7,8]]<=wide[:,[4,7,8]]).all()
    assert len(wide)==3766 and len(set(wide[:,0]))==661 and len(set(wide[:,1]))==273
    assert (output["words"][:,:,4:]<=wide[:,6,None,None]).all()
    assert output["segments"].max()<=10 and output["segments"].min()>=0
    assert output["hits"][:,0,4].sum()==1767
    assert np.concatenate(support)[:,2].sum()==963
    return logs,reference,domains,np.array(domain_ids),small,wide,output


def comparison(deltas,meta):
    by_dialogue=ci_table(deltas,meta[:,0])
    by_set=ci_table(deltas,meta[:,1])
    output={}
    for k,(a,b) in enumerate(PAIRS[:deltas.shape[1]]):
        delta=deltas[:,k]
        win=int((delta>0).sum())
        loss=int((delta<0).sum())
        assert win-loss==int(delta.sum())
        output[a+"_vs_"+b]=dict(win=win,loss=loss,net=win-loss,
            difference_pp=round(100*(win-loss)/len(delta),6),
            ci95_dialogue=by_dialogue[k],ci95_docset=by_set[k])
    return output


def summarize(ref,domains,ids,small,wide,output,cap):
    span=slice(4,8) if cap else slice(0,4)
    hits,words,segments=[output[key][:,:,span].reshape(len(wide),8)
                         for key in ("hits","words","segments")]
    for k,model in enumerate(METHODS):
        assert int(hits[:,k].sum())==ref["hits"][model]
        assert int(words[:,k].sum())==ref["word_sum"][model]
        assert int(segments[:,k].sum())==ref["unit_sum"][model]
    metrics={}
    for j,name in enumerate(NAMES):
        metrics[name]={"complete":int(hits[:,j].sum()),
                       "complete_pct":round(100*float(hits[:,j].mean()),6),
                       "mean_words":round(float(words[:,j].mean()),6),
                       "mean_segments":round(float(segments[:,j].mean()),6)}
    diffs=np.column_stack([hits[:,POS[a]]-hits[:,POS[b]] for a,b in PAIRS])
    contrasts=comparison(diffs,small)
    masks={name:(ids==i) for i,name in enumerate(domains)}
    ok=small[:,3]<=10
    if cap:
        ok &= small[:,5]<=small[:,6]
    old=(small[:,4]>0)&ok
    new=(wide[:,4]>0)&ok
    assert (old<=new).all()
    assert not hits[~new].any() and not hits[~old,:4].any()
    masks.update(single=small[:,3]==1,multiple=small[:,3]>1,
                 same_doc=small[:,2]==1,switched=small[:,2]==0,no_prev_doc=small[:,2]<0,
                 old_reachable=old,newly_reachable=new&~old,outside_both=~new)
    sub={}
    for name,mask in masks.items():
        row={"n":int(mask.sum()),"complete":dict(zip(NAMES,map(int,hits[mask].sum(axis=0))))}
        if name in ref["slices"]:
            assert row["n"]==ref["slices"][name]["n"]
            assert all(row["complete"]["O."+m]==ref["slices"][name]["hits"][m] for m in METHODS)
        if mask.any():
            row["X.D_vs_O.D"]=comparison(diffs[mask,:1],small[mask])["X.D_vs_O.D"]
        sub[name]=row
    for family in (domains,("single","multiple"),("same_doc","switched","no_prev_doc"),
                   ("old_reachable","newly_reachable","outside_both")):
        assert sum(sub[k]["n"] for k in family)==len(wide)
        for name in NAMES:
            assert sum(sub[k]["complete"][name] for k in family)==metrics[name]["complete"]
    return {"metrics":metrics,"contrasts":contrasts,"subsets":sub}


def study():
    checked()
    logs,ref,domains,ids,small,wide,output=collect()
    out={"protocol_sha256_lf":PROTOCOL,"source_url":md.URL,
         "source_sha256":{k:v[1] for k,v in md.MEMBERS.items()},
         "strict_baseline_sha256_lf":encoder.digest(STRICT/"results.json"),
         "validation_source_sha256_lf":encoder.digest(FUSION/"results.json"),
         "program_sha256_lf":{p.name:encoder.digest(p) for p in
                              [HERE/"build_inductive.py",HERE/"fit_inductive.py",Path(__file__)]},
         "folds":logs,"n":len(wide),"dialogues":len(set(small[:,0])),
         "document_sets":len(set(small[:,1])),"seed":md.SEED,"resamples":10000}
    for budget in ("ten","cap_F_words"):
        stats=summarize(ref[budget],domains,ids,small,wide,output,budget=="cap_F_words")
        print(budget,{k:v["complete"] for k,v in stats["metrics"].items()},flush=True)
        print("X.D_vs_O.D",stats["contrasts"]["X.D_vs_O.D"],flush=True)
        out[budget]=stats
    return out


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    path=HERE/"results.json"
    encoded=json.dumps(study(),indent=2,ensure_ascii=False)+"\n"
    if args.check:
        assert path.read_text(encoding="utf8")==encoded
        print("Strict induction results match.")
    else:
        path.write_text(encoded,encoding="utf8",newline="\n")
