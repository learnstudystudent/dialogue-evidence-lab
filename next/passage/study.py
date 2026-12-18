"""Previously declared post-hoc diagnostic. See PROTOCOL.md. No refitting."""
from __future__ import annotations
from hashlib import sha256
import json
from time import perf_counter
import numpy as np
from bids import check_lock,HERE,ROOT,inputs,prior,old_eval,verified,ft,NAMES,NEW,Active,Bids,DIGEST

PAIRS=[("P.XG",m) for m in NAMES if m!="P.XG"] + [
    ("Full.XG","Full.XI"),("Full.XG","Full.OG"),("P.XI","X.I"),("P.OG","O.D"),
    ("Oonly.G","O.D"),("P.Bmax","All.Bmax"),("P.Bsum","All.Bsum")]


def predict(data):
    ctx,docs,entries,first,pv,lookup,info=data
    models=prior.load_models()
    cases={}
    counts=np.zeros(2,dtype=np.int64)
    t0=perf_counter()
    sig=sha256()
    with ft.threadpool_limits(limits=3,user_api="blas"):
        for latest in range(1,max(first.values())+1):
            lib=Active(docs,entries,first,pv,latest)
            bids=Bids(lib)
            for key in ctx:
                if key[1]<2 or latest>1 and key[1]!=latest:
                    continue
                predictions,stats=bids.score(ctx[key],lookup,models)
                counts+=np.asarray(stats)
                name="static" if latest==1 else "rolling"
                for budget,(chosen,costs,row) in zip(("ten","F"),predictions):
                    sub=name+"."+budget
                    cases.setdefault(sub,{})[key]=(chosen,costs,row)
                    sig.update(json.dumps([key,sub,row.limit,[sorted(chosen[m]) for m in NAMES],
                        [costs[m] for m in NAMES]],separators=(",",":")).encode("utf8")+b"\n")
            print("snapshots through",latest,round(perf_counter()-t0,1),flush=True)
            del lib,bids
    assert len(cases)==4 and all(len(v)==416 for v in cases.values())
    return cases,dict(common_groups=int(counts[0]),different_XG_scores=int(counts[1]),
                      prediction_sha256=sig.hexdigest())


def evaluate(name,records,truth,first,ref):
    ids=[]
    masks=[]
    words=[]
    units=[]
    possible=[]
    topoffs={m:[0,0,0] for m in NEW}
    cap=0
    for key in sorted(truth):
        groups=truth[key]
        output,cost,row=records[key]
        current=key[1] if name.startswith("rolling") else 1
        if row.limit is not None:
            cap+=row.limit
        ids.append(key[0])
        masks.append([int(any(g<=output[m] for g in groups)) for m in NAMES])
        words.append([cost[m] for m in NAMES])
        units.append([len(output[m]) for m in NAMES])
        eligible=[(g,p) for g,(w,p) in groups.items() if len(g)<=10
                  and (row.limit is None or w<=row.limit) and all(first.get(i,99)<=current for i in p)]
        pools=[{pid for pid,j in pool} for pool in row.pools]
        can=[any(p<=pool for g,p in eligible) for pool in pools]
        possible.append([bool(eligible),*(any(g<=pool for g,p in eligible) for pool in row.pools),*can])
        for i,m in enumerate(NAMES):
            if m not in NEW:
                continue
            if m.startswith("All."):
                allowed=bool(eligible)
            else:
                allowed=can[int(m!="Oonly.G")]
            assert masks[-1][i]<=allowed
            extra=output[m]-row.pools[0 if m=="Oonly.G" else 1]
            if extra:
                stats=topoffs[m]
                stats[0]+=1
                stats[1]+=len(extra)
                stats[2]+=int(masks[-1][i] and not any(g<=output[m]-extra for g in groups))
    y=np.asarray(masks,dtype=np.int64)
    assert len(y)==399 and len(set(ids))==86
    def sums(value):
        return dict(zip(NAMES,map(int,np.asarray(value).sum(0))))
    def col(n):
        return y[:,NAMES.index(n)]
    available=dict(zip(("catalog_budget","O_old","X_old","O_touched","X_touched"),
                    map(int,np.asarray(possible).sum(0))))
    gap=np.array([col(m)-col(n) for m,n in PAIRS]).T
    result=dict(n=len(ids),dialogs=len(set(ids)),cap_word_sum=cap or None,hits=sums(y),word_sum=sums(words),
         sentence_sum=sums(units),reachable=available,
         extra_vs_old_pool={m:dict(any_extra=d[0],sentences=d[1],hits_needing_extra=d[2])
                            for m,d in topoffs.items()},
         comparisons=dict(zip((a+"-"+b for a,b in PAIRS),old_eval.paired(gap,ids))))
    assert available["catalog_budget"]==ref["reachable"]["catalog_and_budget"]
    assert available["O_old"]==ref["reachable"]["O_pool_and_budget"]
    assert available["X_old"]==ref["reachable"]["X_pool_and_budget"]
    assert result["cap_word_sum"]==ref["cap_word_sum"]
    for metric in ("hits","word_sum","sentence_sum"):
        for m in NAMES:
            if m not in NEW:
                assert result[metric][m]==ref[metric][m]
    assert result["comparisons"]["P.XG-X.D"]["net"]==result["hits"]["P.XG"]-ref["hits"]["X.D"]
    return result


def run():
    check_lock()
    data=inputs.prepare()
    old=json.loads((ROOT/"fresh"/"results.json").read_bytes())
    assert old["embeddings"]==data[-1]
    records,info=predict(data)
    print("commitment",info,flush=True)
    truth=old_eval.truth(verified("dev.json"))
    results={k:evaluate(k,v,truth,data[3],old["results"][k]) for k,v in records.items()}
    check_lock()
    return dict(precommitted=DIGEST,checks=info,results=results)


if __name__=="__main__":
    import argparse
    args=argparse.ArgumentParser()
    args.add_argument("--write",action="store_true")
    option=args.parse_args()
    obj=run()
    path=HERE/"results.json"
    if option.write:
        assert not path.exists()
        path.write_bytes((json.dumps(obj,indent=2)+"\n").encode("utf8"))
    else:
        assert json.loads(path.read_bytes())==obj
    for k,b in obj["results"].items():
        print(k,b["hits"],b["comparisons"]["P.XG-X.D"],b["reachable"])
    print("PASS")
