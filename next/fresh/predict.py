"""No labels, answers to the present question or future turns enter the predictors."""
from __future__ import annotations
from dataclasses import dataclass
from hashlib import sha256
import json
from time import perf_counter
import numpy as np
from inputs import ft,md,Active

NAMES=[f"{model}.{decoder}" for model in ("O","X") for decoder in "DIMG"]+list(ft.BASE)
PAIRS=[("X.D","O.D"),("X.I","O.I"),("X.D","X.I"),("X.D","X.M"),("X.D","X.G"),
       ("X.D","F"),("X.D","B"),("X.D","B5"),("X.D","B10"),("X.D","W"),("X.D","R3")]


def redacted(group):
    """Resets previous assistant responses, while keeping the exact turn schedule."""
    return tuple(s if i%2==0 else None for i,s in enumerate(group))


def feature_sets(active,texts,lookup):
    # Equivalent to calling the original context on each prefix. Only the final
    # user message needs a prediction. Prefixes are scored against the same library.
    assert len(texts)%2 and type(texts[-1]) is str
    context=ft.Context(active.index)
    accumulated=np.zeros(active.vectors.shape[1])
    for i,s in enumerate(texts):
        accumulated*=.5
        if s is not None:
            accumulated+=lookup[s]
        if i==len(texts)-1:
            break
        if i%2:
            context.add(False,"" if s is None else s)
        else:
            a=active.index.score(s)
            context.round+=1
            context.h+=a
            context.b*=.5
            context.b+=a
    scores=np.vstack((lookup[texts[-1]],accumulated))@active.vectors.T
    context.supply_semantic_queries(*scores)
    old,new=context.add(True,texts[-1])
    assert context.round==len(texts)
    if all(x is None for x in texts[1::2]):
        assert context.rlen==0 and not context.r.any()
    old["x"]=old["x"][:,:79]
    assert old["cap"]==new["cap"] and set(old["ids"])<=set(new["ids"])
    for info in (old,new):
        ids=info["ids"]
        # All candidate groups are consecutive physical sentences in a single
        # source paragraph. A new paragraph, even from the same article, resets.
        a,b=info["rows"].T
        assert np.all(active.index.doc[ids[a]]==active.index.doc[ids[b]])
        assert np.all(active.index.pos[ids[b]]-active.index.pos[ids[a]]==b-a)
    return old,new


@dataclass(frozen=True)
class Prediction:
    limit: int|None
    selections: tuple
    costs: tuple
    pools: tuple


def decode(active,info,trees,extra=None):
    idx=active.index
    cap=info[0]["cap"]
    options=[None,cap]
    if extra is not None:
        options.append(extra)
    available=[]
    out={b:[] for b in dict.fromkeys(options)}
    for proposal,model in zip(info,trees):
        pool=proposal["ids"]
        available.append(frozenset(active.keys[i] for i in pool))
        x=proposal["x"]
        weight=np.zeros((len(pool),3),dtype=np.int64)
        weight[proposal["run"][:,None]>np.arange(3)]=model[0].score(x)
        single=model[1].score(x[x[:,0]==1])
        for limit,parts in out.items():
            selected=ft.compare(weight,single,idx.words[pool],10,limit)
            assert list(selected)==list("DIMG")
            parts.extend(tuple(map(int,pool[mask])) for mask in selected.values())
    result={}
    for limit,parts in out.items():
        raw=info[0]["selected"][:len(ft.BASE)]
        parts.extend(raw if limit is None else [ft.clip(row,idx.words,limit) for row in raw])
        assert len(parts)==len(NAMES) and all(len(set(part))==len(part)<=10 for part in parts)
        costs=tuple(sum(int(idx.words[i]) for i in part) for part in parts)
        assert limit is None or max(costs)<=limit
        if limit==cap:
            assert costs[NAMES.index('F')]==cap
        sets=tuple(frozenset(active.keys[i] for i in part) for part in parts)
        assert all(sets[i]<=available[i//4] for i in range(8))
        result[limit]=Prediction(limit,sets,costs,tuple(available))
    return tuple(result[b] for b in options)


def load_models():
    return [[ft.Ensemble(ft.TREES/f"{m}_{task}.npz") for task in "gi"] for m in ("lexical","fusion")]


def predict(data):
    ctx,docs,entries,first,pv,lookup,info=data
    t0=perf_counter()
    trees=load_models()
    records={}
    stats={}
    eligible=[key for key in ctx if key[1]>1]
    with ft.threadpool_limits(limits=3,user_api="blas"):
        for latest in range(1,max(first.values())+1):
            lib=Active(docs,entries,first,pv,latest)
            stats[str(latest)]=lib.info
            keys=eligible if latest==1 else [key for key in eligible if key[1]==latest]
            for position,key in enumerate(keys,1):
                texts=ctx[key]
                if latest==1:
                    blank=feature_sets(lib,redacted(texts),lookup)
                    b0,b1=decode(lib,blank,trees)
                    recorded=feature_sets(lib,texts,lookup)
                    r0,r1,shared=decode(lib,recorded,trees,b1.limit)
                    records[key]={"static.ten":r0,"static.F":r1,"blank.ten":b0,
                                  "blank.F":b1,"static.blankF":shared}
                    assert shared.limit==b1.limit
                else:
                    d0,d1=decode(lib,feature_sets(lib,texts,lookup),trees)
                    records[key].update({"rolling.ten":d0,"rolling.F":d1})
                if position%100==0:
                    print("predicted",latest,position,len(keys),round(perf_counter()-t0,1),flush=True)
            print("library",latest,lib.info,len(keys),round(perf_counter()-t0,1),flush=True)
            del lib
    assert len(records)==416 and all(len(r)==7 for r in records.values())
    return records,stats


def trace(records):
    h=sha256()
    for key,row in sorted(records.items()):
        for mode,p in sorted(row.items()):
            data=(key,mode,p.limit,p.costs,[sorted(q) for q in p.selections],[sorted(q) for q in p.pools])
            h.update(json.dumps(data,ensure_ascii=False,separators=(",",":")).encode("utf8")+b"\n")
    return h.hexdigest()
