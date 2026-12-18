"""Locked InSCIt evaluation. The prediction stage receives only the public search inputs."""
from __future__ import annotations
import argparse
from collections import Counter
import json
from time import perf_counter
from source import ROOT,HERE,verified,inspect
from inputs import ft,md,prepare,segment
from predict import predict,trace,NAMES,PAIRS
import lock
import numpy as np


def truth(dev):
    """Keep every eligible turn, even when the library cannot reach any reference."""
    gold={}
    for cid,sample in dev.items():
        for i,t in enumerate(sample["turns"],1):
            if i==1:
                continue
            refs={}
            for label in t["labels"]:
                all_words={}
                ps=set()
                for para in label["evidence"]:
                    pid=para["passage_id"]
                    ps.add(pid)
                    for j,s in enumerate(segment(para["passage_text"])):
                        all_words[pid,j]=len(md.qa.words(s))
                if all_words:
                    refs[frozenset(all_words)]=(sum(all_words.values()),frozenset(ps))
            if refs:
                gold[cid,i]=refs
    return gold


def evaluate_one(pred,gold,first,through):
    in_catalog=[g for g,(size,pids) in gold.items() if all(first.get(pid,1<<30)<=through for pid in pids)]
    fits=[g for g in gold if len(g)<=10 and (pred.limit is None or gold[g][0]<=pred.limit)]
    can=[g for g in in_catalog if g in fits]
    pools=[any(g<=p for g in can) for p in pred.pools]
    hits=[int(any(g<=s for g in gold)) for s in pred.selections]
    assert all(len(s)<=10 and all(first[pid]<=through for pid,_ in s) for s in pred.selections)
    assert not any(hits) or can
    assert max(hits[:4])<=pools[0]<=pools[1] and max(hits[4:8])<=pools[1]
    return hits,[bool(in_catalog),bool(fits),bool(can),*pools]


def paired(delta,cluster):
    x=np.asarray(delta,dtype=np.int64)
    if x.ndim==1:
        x=x[:,None]
    ci=ft.ci_table(x,np.array(cluster))
    out=[]
    for j,d in enumerate(x.T):
        assert all(abs(z)<=1 for z in d)
        out.append(dict(win=int((d>0).sum()),loss=int((d<0).sum()),net=int(d.sum()),
                        pp=round(100*float(d.mean()),6),ci_dialog=ci[j]))
    return out


def aggregate(records,gold,first):
    codes=sorted(gold)
    dialogs=[key[0] for key in codes]
    assert set(gold)<=set(records) and len(codes)==399 and len(set(dialogs))==86
    def hist(values):
        return {str(k):int(v) for k,v in sorted(Counter(values).items())}
    attr={
        "n":len(codes),"dialogs":len(set(dialogs)),
        "alternative_count":hist(len(gold[k]) for k in codes),
        "min_paragraphs":hist(min(len(v[1]) for v in gold[k].values()) for k in codes),
        "min_sentences":hist(min(len(g) for g in gold[k]) for k in codes),
        "turn_number":hist(k[1] for k in codes),
    }
    report={}
    tables={}
    stored={}
    for mode in records[codes[0]]:
        predictions=[records[key][mode] for key in codes]
        meta=[evaluate_one(p,gold[key],first,key[1] if mode.startswith("rolling") else 1)
              for key,p in zip(codes,predictions)]
        y=np.asarray([m[0] for m in meta],dtype=np.int64)
        tests=np.asarray([m[1] for m in meta],dtype=np.int64)
        tables[mode]=y
        stored[mode]=tests
        costs=np.asarray([p.costs for p in predictions])
        counts=np.asarray([[len(s) for s in p.selections] for p in predictions])
        limited=not mode.endswith("ten")
        assert all((p.limit is not None)==limited for p in predictions)
        cap=sum(p.limit for p in predictions) if limited else None
        if limited:
            assert np.all(costs<=np.asarray([p.limit for p in predictions])[:,None])
        def total(matrix):
            return dict(zip(NAMES,map(int,matrix.sum(axis=0))))
        pairs=np.column_stack([y[:,NAMES.index(a)]-y[:,NAMES.index(b)] for a,b in PAIRS])
        result={
            "cap_word_sum":cap,
            "reachable":dict(zip(("catalog","budget","catalog_and_budget","O_pool_and_budget","X_pool_and_budget"),
                                 map(int,tests.sum(axis=0)))),
            "hits":total(y),"word_sum":total(costs),"sentence_sum":total(counts),
            "comparisons":dict(zip((a+"-"+b for a,b in PAIRS),paired(pairs,dialogs))),
        }
        # Report primary misses as a disjoint partition, not as reasons inferred from labels.
        if mode in ("static.F","rolling.F"):
            result["X_misses"]={"outside_catalog":len(codes)-int(tests[:,0].sum()),
                "in_catalog_no_budget":int((tests[:,0]-tests[:,2]).sum()),
                "in_catalog_and_budget_outside_X_pool":int((tests[:,2]-tests[:,4]).sum()),
                "reachable_not_selected":int((tests[:,4]-y[:,NAMES.index("X.D")]).sum())}
            assert sum(result["X_misses"].values())+result["hits"]["X.D"]==len(codes)
        report[mode]=result
    for name in ["O.D","X.D"]:
        j=NAMES.index(name)
        attr["blank_minus_recorded_"+name]=paired(tables["blank.F"][:,j]-tables["static.blankF"][:,j],dialogs)[0]
    assert report["blank.F"]["cap_word_sum"]==report["static.blankF"]["cap_word_sum"]
    assert np.all(stored["rolling.F"][:,0]>=stored["static.F"][:,0])
    assert all((records[k]["blank.F"].limit==records[k]["static.blankF"].limit) for k in records)
    return attr,report


def run(device):
    start=perf_counter()
    frozen=lock.require()
    data=prepare(device)
    # Predict all 416 noninitial turns in all declared settings before consulting gold.
    records,stats=predict(data)
    commitment=trace(records)
    print("prediction_sha256",commitment,flush=True)
    dev,raw=verified("dev.json"),verified("bm25_dev.json")
    meta=inspect(dev,raw)
    gold=truth(dev)
    attr,scores=aggregate(records,gold,data[3])
    assert lock.require()==frozen
    obj=dict(lock_sha256=frozen,source=meta,libraries=stats,embeddings=data[-1],
             prediction_sha256=commitment,eligible=attr,results=scores)
    print("elapsed",round(perf_counter()-start,1),flush=True)
    return obj


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--device",choices=["auto","cpu","cuda"],default="auto")
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    value=run(args.device)
    p=HERE/"results.json"
    for label in ("static.F","static.ten","rolling.F","rolling.ten","blank.F"):
        x=value["results"][label]
        print(label,x["hits"]["O.D"],x["hits"]["X.D"],x["comparisons"]["X.D-O.D"],x["reachable"])
    if args.write:
        if p.exists():
            raise FileExistsError("Locked results already exist. Use the default read-only check.")
        p.write_bytes((json.dumps(value,indent=2)+"\n").encode())
    else:
        assert json.loads(p.read_bytes())==value
        print("PASS")
