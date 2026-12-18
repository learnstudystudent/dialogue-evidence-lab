"""Rebuild each training universe from three source domains, including all E5 rankings."""
from __future__ import annotations

import os
os.environ["OMP_NUM_THREADS"]="2"
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["MKL_NUM_THREADS"]="2"
import argparse
from concurrent.futures import ProcessPoolExecutor
import gc
from hashlib import sha256
import json
from pathlib import Path
import sys
from time import perf_counter

import numpy as np
from threadpoolctl import threadpool_limits

HERE=Path(__file__).resolve().parent
CACHE=HERE/".cache"
FUSION=HERE.parent/"fusion"
STRICT=HERE.parent/"inductive"
PROTOCOL="924690762f986e15fa6f9422b8d5e505832a11a8e6d9332769314c23e9af75a9"
sys.dont_write_bytecode=True
sys.path.insert(0,str(FUSION))
from fusion_data import DENSE,encoder,load_matrix,md,visible_queries
from features import Context
from prepare_fusion import append,initialize,summarize
from prepare import ground


def read(path):
    return json.loads(path.read_text(encoding="utf8"))


def checked():
    if not __debug__ or encoder.digest(HERE/"PROTOCOL.md")!=PROTOCOL:
        raise RuntimeError("Protocol or assertion configuration changed.")
    CACHE.mkdir(exist_ok=True)


def text_hash(text):
    return sha256(text.encode("utf8")).hexdigest()


def row_map():
    """Resolve the read-only pretrained embedding files, independent of any fold."""
    docs=sorted(md.md2d_entries(md.data("doc")["doc_data"]))
    passages=[title+" "+body for _,_,title,body in docs]
    dialogs=md.data("dial_train")["dial_data"]
    streams=(((t["role"],t["utterance"]) for t in chat["turns"])
             for name in sorted(dialogs) for chat in dialogs[name])
    q=visible_queries(streams)
    load_matrix("passages",passages,"passage",DENSE/".cache")
    load_matrix("train_utterances",q.utterances,"query",FUSION/".cache")
    pkeys={text_hash(json.dumps(k,ensure_ascii=False)):i for i,(k,*_) in enumerate(docs)}
    qkeys={text_hash(text):i for i,text in enumerate(q.utterances)}
    assert len(pkeys)==35659 and len(qkeys)==len(q.utterances)
    return pkeys,qkeys


def project(rows,text_keys,path):
    # No similarities or ranks are computed on the full matrix.
    ids=np.asarray([rows[k] for k in text_keys],dtype=np.int64)
    assert len(np.unique(ids))==len(ids)
    fixed=np.load(path,allow_pickle=False,mmap_mode="r")
    out=np.array(fixed[ids],dtype=np.float64,copy=True)
    assert out.shape==(len(ids),384) and np.isfinite(out).all()
    return out


def source_only(held,domain_docs,domain_talks,pkeys,qkeys):
    names=sorted(domain_docs)
    exclude=names[held]
    docs={k:domain_docs[k] for k in names if k!=exclude}
    chats={k:domain_talks[k] for k in names if k!=exclude}
    index=md.Index(md.md2d_entries(docs))
    assert exclude not in chats and all(k[0]!=exclude for k in index.keys)
    dialogs=[(d,chat["turns"]) for d in sorted(chats) for chat in chats[d]]
    assert all(d!=exclude for d,_ in dialogs)
    queries=visible_queries((((t["role"],t["utterance"]) for t in turns) for _,turns in dialogs))
    p=project(pkeys,(text_hash(json.dumps(k,ensure_ascii=False)) for k in index.keys),
              DENSE/".cache/passages.npy")
    u=project(qkeys,(text_hash(text) for text in queries.utterances),
              FUSION/".cache/train_utterances.npy")
    assert len(p)==index.n and len(u)==len(queries.utterances)
    return names,index,dialogs,queries,p,u


def semantic(queries,p,u):
    with threadpool_limits(limits=2,user_api="blas"):
        for first in range(0,len(queries.prefixes),64):
            batch=queries.prefixes[first:first+64]
            vectors=np.zeros((2*len(batch),384),dtype=np.float64)
            for j,(_,_,ids) in enumerate(batch):
                vectors[2*j]=u[ids[-1]]
                for idx in ids:
                    vectors[2*j+1]*=.5
                    vectors[2*j+1]+=u[idx]
            values=vectors@p.T
            for j,(d,t,_) in enumerate(batch):
                yield d,t,values[2*j],values[2*j+1]


def verify_sparse(table,held,fold):
    result={}
    with np.load(STRICT/f".cache/exclude_{held}_use_{fold}.npz",allow_pickle=False) as ref:
        for target in ("g","i"):
            y=np.concatenate(table[target+"y"])
            assert np.array_equal(ref[target+"y"],y)
            x=np.concatenate(table[target+"x"])[:,:79]
            old=ref[target+"x"]
            assert x.shape==old.shape
            maxerr=0.
            for first in range(0,len(x),4096):
                a,b=x[first:first+4096],old[first:first+4096]
                maxerr=max(maxerr,float(np.abs(a-b).max(initial=0)))
                assert np.allclose(a,b,rtol=1e-6,atol=1e-6)
            result[target]={"n":len(y),"positive":int(y.sum()),"max_abs_difference":maxerr}
            del x,old
    return result


def build(held):
    checked()
    started=perf_counter()
    pkeys,qkeys=read(CACHE/"array_rows.json")
    names,index,dialogs,q,passages,voices=source_only(
        held,md.data("doc")["doc_data"],md.data("dial_train")["dial_data"],pkeys,qkeys)
    excluded=names[held]
    reference=read(STRICT/"results.json")["folds"][excluded]
    assert reference["held_out"]==excluded and index.n==reference["index_size"]
    report={"held_out":excluded,"index_size":index.n,"source_turns":{},"sparse_checks":{},
            "source_utterances":len(voices),"source_user_prefixes":len(q.prefixes),
            "semantic_candidates":{}}
    dense=semantic(q,passages,voices)
    processed=0
    for fold,domain in enumerate(names):
        if fold==held:
            continue
        records=[initialize(fold),initialize(fold)]
        for d,(source,turns) in enumerate(dialogs):
            if source!=domain:
                continue
            state=Context(index)
            decisions=[{},{}]
            for i,t in enumerate(turns):
                user=t["role"]=="user"
                if user:
                    dialog,turn,ea,eb=next(dense)
                    assert (dialog,turn)==(d,i) and len(ea)==len(eb)==index.n
                    state.supply_semantic_queries(ea,eb)
                    processed+=1
                predicted=state.add(user,t["utterance"])
                if predicted is not None:
                    for slot,variant in zip(decisions,predicted,strict=True):
                        slot[i]=variant
            sparse=ground(domain,turns,decisions[0],index)
            expanded=ground(domain,turns,decisions[1],index)
            for a,b in zip(sparse,expanded,strict=True):
                assert a[3:6]==b[3:6] and a[6]<=b[6] and a[1].sum()<=b[1].sum()
                for view,row in zip(records,(a,b),strict=True):
                    append(view,row,d+1,-1,True)
        original,full=(r["table"] for r in records)
        report["sparse_checks"][domain]=verify_sparse(original,held,fold)
        original.clear()
        n=len(full["gy"])
        report["source_turns"][domain]=n
        assert n==reference["source_turns"][domain]
        report["semantic_candidates"][domain]=summarize(np.asarray(full["meta"]))
        tables={k:np.concatenate(full[k]) for k in ("gx","gy","ix","iy")}
        assert tables["gx"].shape[1]==tables["ix"].shape[1]==113
        np.savez(CACHE/f"exclude_{held}_train_{fold}.npz",**tables)
        print("held",excluded,"source",domain,"eligible",n,"pool",
              report["semantic_candidates"][domain]["in_pool"],"seconds",round(perf_counter()-started,1),
              flush=True)
        del tables,records,original,full
        gc.collect()
    assert next(dense,None) is None and processed==len(q.prefixes)
    assert report["source_turns"]==reference["source_turns"]
    for target in ("g","i"):
        for metric in ("n","positive"):
            assert sum(row[target][metric] for row in report["sparse_checks"].values())==reference[target][metric]
    (CACHE/f"source_{held}.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
    return excluded


if __name__=="__main__":
    checked()
    parser=argparse.ArgumentParser()
    parser.add_argument("--jobs",type=int,choices=(1,2),default=2)
    parser.add_argument("--held",type=int,choices=range(4))
    args=parser.parse_args()
    (CACHE/"array_rows.json").write_text(json.dumps(row_map()),encoding="utf8")
    jobs=[args.held] if args.held is not None else list(range(4))
    with ProcessPoolExecutor(max_workers=args.jobs) as workers:
        print("Checked source-only folds",list(workers.map(build,jobs)))
