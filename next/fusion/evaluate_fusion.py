"""Paired aggregate evaluation of the frozen 2 x 2 pooled-study design."""
from __future__ import annotations

import argparse
import hashlib
import json
import numpy as np

from fusion_data import CACHE,DECISION,DENSE,HERE,PROTOCOL,checked,encoder,md
from evaluate import ci_table

ARMS=("O","S","C","X")
MODELS=("D","I","M","G")
NAMES=tuple(f"{arm}.{model}" for arm in ARMS for model in MODELS)
POS={key:i for i,key in enumerate(NAMES)}
PAIRS=(("X.D","O.D"),("X.D","X.I"),("X.D","X.M"),("X.D","X.G"),
       ("S.D","O.D"),("C.D","O.D"),("X.D","S.D"),("X.D","C.D"),
       ("X.I","O.I"),("X.M","O.M"),("X.G","O.G"),
       ("O.D","O.I"),("S.D","S.I"),("C.D","C.I"))


def read(path):
    return json.loads(path.read_text(encoding="utf8"))


def checked_arrays():
    source={k:read(CACHE/f"build_{k}.json") for k in ("train","validation")}
    fit={arm:read(CACHE/f"fit_{arm}.json") for arm in ARMS if arm!="O"}
    for task in ("g","i"):
        x,c=fit["X"]["models"][task],fit["C"]["models"][task]
        assert x["labels_sha256"]==c["labels_sha256"] and x["n"]==c["n"]
    assert fit["C"]["features"]==79 and fit["S"]["features"]==fit["X"]["features"]==113
    validation={pool:[] for pool in ("S","X")}
    predictions={k:[] for k in ("y","spend","count")}
    source_ids=[]
    for fold in range(4):
        for variant in ("S","X"):
            with np.load(CACHE/f"validation_{fold}_{variant}.npz",allow_pickle=False) as f:
                validation[variant].append(f["meta"])
        small,wide=[validation[k][-1] for k in ("S","X")]
        assert np.array_equal(small[:,[0,1,2,3,5,6,9]],wide[:,[0,1,2,3,5,6,9]])
        assert (small[:,[4,7,8]]<=wide[:,[4,7,8]]).all()
        source_ids.extend([fold]*len(small))
        per_arm={k:[] for k in predictions}
        for arm in ARMS:
            with np.load(CACHE/f"decoded_{arm}_{fold}.npz",allow_pickle=False) as f:
                for k in predictions:
                    per_arm[k].append(f[k])
                assert (f["spend"][:,4:]<=small[:,[6]]).all() and f["count"].max()<=10
                corresponding=small if arm in ("O","S") else wide
                assert (f["y"]<=corresponding[:,[4]]).all()
            if arm=="O":
                with np.load(DECISION/f".cache/decoded_all_{fold}.npz",allow_pickle=False) as f:
                    for k in predictions:
                        assert np.array_equal(f[k],per_arm[k][0])
            else:
                for task in ("g","i"):
                    score=np.load(CACHE/f"score_{arm}_{fold}_{task}.npy",allow_pickle=False)
                    expected=fit[arm]["models"][task]["score_sha256"][str(fold)]
                    assert hashlib.sha256(score.astype("<i8").tobytes()).hexdigest()==expected
        for k in predictions:
            predictions[k].append(np.stack(per_arm[k],axis=1))
    predictions={k:np.concatenate(v) for k,v in predictions.items()}
    small,wide=[np.concatenate(validation[k]) for k in ("S","X")]
    assert predictions["y"].shape==(3766,4,8)
    assert len(set(small[:,0]))==661 and len(set(small[:,1]))==273
    assert int(predictions["y"][:,0,4].sum())==1817
    return source,fit,small,wide,np.asarray(source_ids),predictions


def compare(delta):
    gain=int((delta>0).sum())
    loss=int((delta<0).sum())
    assert gain-loss==int(delta.sum())
    return {"win":gain,"loss":loss,"net":gain-loss,
            "difference_pp":round(100*(gain-loss)/len(delta),6) if len(delta) else None}


def assess(small,wide,source_ids,predictions,domains,use_cap):
    selected=slice(4,8) if use_cap else slice(0,4)
    y,spend,sizes=[predictions[k][:,:,selected].reshape(len(small),-1) for k in ("y","spend","count")]
    if use_cap:
        assert (spend<=small[:,[6]]).all()
    feasible=(small[:,3]<=10)
    if use_cap:
        feasible &= small[:,5]<=small[:,6]
    original=feasible & (small[:,4]>0)
    expanded=feasible & (wide[:,4]>0)
    assert (original<=expanded).all()
    assert not y[~expanded].any()
    assert not y[~original,:8].any()
    diff=np.column_stack([y[:,POS[a]]-y[:,POS[b]] for a,b in PAIRS])
    by_dialog=ci_table(diff,small[:,0])
    by_docset=ci_table(diff,small[:,1])
    summary={}
    for i,(a,b) in enumerate(PAIRS):
        summary[a+"_vs_"+b]={**compare(diff[:,i]),"ci_dialogue":by_dialog[i],"ci_docset":by_docset[i]}
    metrics={name:{"complete":int(y[:,j].sum()),"complete_pct":round(100*float(y[:,j].mean()),6),
                   "mean_words":round(float(spend[:,j].mean()),6),
                   "mean_segments":round(float(sizes[:,j].mean()),6)}
             for j,name in enumerate(NAMES)}
    slices={domain:source_ids==fold for fold,domain in enumerate(domains)}
    slices.update(single=small[:,3]==1, multiple=small[:,3]>1, same_doc=small[:,2]==1,
                  switched_doc=small[:,2]==0, no_previous_doc=small[:,2]==-1,
                  old_reachable=original, newly_reachable=expanded & ~original,
                  outside_both=~expanded, original_group=small[:,8]>0,
                  new_group=(small[:,8]==0)&(wide[:,8]>0), neither_group=wide[:,8]==0)
    groups={}
    for label,mask in slices.items():
        groups[label]={"n":int(mask.sum()),"complete":dict(zip(NAMES,map(int,y[mask].sum(axis=0)))),
                       "X.D_vs_O.D":compare(diff[mask,0])}
    for partition in (domains,("single","multiple"),("same_doc","switched_doc","no_previous_doc"),
                      ("old_reachable","newly_reachable","outside_both"),
                      ("original_group","new_group","neither_group")):
        assert sum(groups[tag]["n"] for tag in partition)==len(y)
        assert all(sum(groups[tag]["complete"][name] for tag in partition)==metrics[name]["complete"]
                   for name in NAMES)
    upper={}
    for name,meta in (("original",small),("expanded",wide)):
        upper[name]={"whole_pool":int(meta[:,4].sum()),"with_budget":int((feasible&(meta[:,4]>0)).sum()),
                     "modeled":int(meta[:,8].sum()),
                     "modeled_with_budget":int((feasible&(meta[:,8]>0)).sum())}
    return {"metrics":metrics,"contrasts":summary,"subsets":groups,"ceilings":upper}


def study():
    checked()
    source,fit,small,wide,domain_ids,outputs=checked_arrays()
    domains=source["validation"]["domains"]
    assert source["train"]["domains"]==domains
    previous=read(DECISION/"results.json")
    out={"protocol_sha256_lf":PROTOCOL,"seed":md.SEED,"resamples":10000,
         "source_url":md.URL,"data_sha256":{k:v[1] for k,v in md.MEMBERS.items()},
         "original_result_sha256_lf":encoder.digest(DECISION/"results.json"),
         "encoder":read(CACHE/"train_utterances.json"),
         "code_sha256_lf":{str(path.relative_to(HERE.parent)):encoder.digest(path)
           for path in [*(HERE/k for k in ("features.py","fusion_data.py","prepare_fusion.py",
                                           "fit_fusion.py","decode_fusion.py","evaluate_fusion.py")),
                        *(DENSE/k for k in ("encoder.py","vectors.py")),
                        *(DECISION/k for k in ("fit.py","prepare.py","packing.py","retrieve.py","evaluate.py"))]},
         "build":source,"fit":fit}
    for budget in ("ten","cap_F_words"):
        result=assess(small,wide,domain_ids,outputs,domains,budget=="cap_F_words")
        for model in MODELS:
            assert result["metrics"]["O."+model]["complete"]==previous["pooled"][budget]["hits"][model]
        out[budget]=result
        print(budget,{key:value["complete"] for key,value in result["metrics"].items()},flush=True)
        print("X.D_vs_O.D",result["contrasts"]["X.D_vs_O.D"],flush=True)
    return out


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    path=HERE/"results.json"
    encoded=json.dumps(study(),indent=2,ensure_ascii=False)+"\n"
    if args.check:
        assert path.read_text(encoding="utf8")==encoded
        print("All registered fusion summary values match.")
    else:
        path.write_text(encoded,encoding="utf8",newline="\n")
