"""Transfer pooled O and X, with no target-corpus learning or external inference."""
from pathlib import Path
import sys
import argparse
import json
from time import perf_counter
from functools import lru_cache

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT/p) for p in ("use","fusion","cross_corpus","decision","dense")]
from trees import CACHE as TREES,Ensemble
from features import Context
import encoder
import transfer as source
from retrieve import clip,BASE
from evaluate import ci_table
from packing import compare
import numpy as np
from threadpoolctl import threadpool_limits

NAMES = ["O."+k for k in "DIMG"]+["X."+k for k in "DIMG"]+["E","F"]
PAIRS = [("X.D","O.D"),("X.I","O.I"),("X.D","X.I"),("X.D","X.M"),("X.D","X.G"),("X.D","E"),("X.D","F")]
encoder.CACHE = HERE/".cache"


def prepare(tag,refresh,device):
    docs,heading,items = source.read(tag)
    corpus = source.Corpus(docs,heading)
    passages = [((heading[i]+" ") if heading[i] else "")+doc[a:b] for i,doc in enumerate(docs)
                for a,b in corpus.bounds[i]]
    assert len(passages)==corpus.index.n
    queries = {}
    for _,qs,ans,_ in items:
        assert len(qs)==len(ans)
        for j,q in enumerate(qs):
            if j:
                queries.setdefault(ans[j-1],len(queries))
            queries.setdefault(q,len(queries))
    @lru_cache(None)
    def model():
        return encoder.Encoder(device)
    p,mp = encoder.matrix(tag+"_p",passages,"passage",False,model,refresh)
    u,mu = encoder.matrix(tag+"_q",list(queries),"query",False,model,refresh)
    print(tag,len(p),len(u),"encoded",flush=True)
    hashes = {k:dict(hash=v["vector_sha256"],stats=v["stats"]) for k,v in (("p",mp),("q",mu))}
    return corpus,items,p.astype(float),u.astype(float),queries,hashes


def visible(tag,corp,qs,past,words,vecs,passages):
    ctx = Context(corp.index)
    memory = np.zeros(vecs.shape[1])
    v = []
    for t,q in enumerate(qs):
        if t:
            memory = memory*.5+vecs[words[past[t-1]]]
        a = vecs[words[q]]
        memory = memory*.5+a
        v.extend([a,memory])
    scores = np.asarray(v)@passages.T
    for t,q in enumerate(qs):
        if t:
            ctx.add(False,past[t-1])
        ctx.supply_semantic_queries(*scores[2*t:2*t+2])
        old,new = ctx.add(True,q)
        if not t:
            continue
        assert set(old["ids"])<=set(new["ids"]) and old["cap"]==new["cap"]
        old["x"] = old["x"][:,:79]
        prev = past[t-1]
        anchor = None if tag=="coqa" and source.norm(prev)=="unknown" else corp.lookup(prev)
        f = old["selected"][list(BASE).index("F")]
        e = f if anchor is None else corp.balanced(anchor)
        yield t,(old,new,e,f)


def answer(case,index,models):
    old,new,e,f = case
    cap = old["cap"]
    out,words,pools = [[],[]],[[],[]],[]
    for p,model in zip((old,new),models):
        pool = p["ids"]
        cost = index.words[pool]
        pools.append(frozenset(map(int,pool)))
        x = p["x"]
        w = np.zeros((len(pool),3),dtype=np.int64)
        w[p["run"][:,None]>np.arange(3)] = model[0].score(x)
        single = model[1].score(x[x[:,0]==1])
        for j,b in enumerate((None,cap)):
            masks = compare(w,single,cost,10,b)
            for mask in masks.values():
                out[j].append(frozenset(map(int,pool[mask])))
                words[j].append(int(cost[mask].sum()))
    for j in range(2):
        for v in (e,f):
            z = clip(v,index.words,cap) if j else v
            out[j].append(frozenset(z))
            words[j].append(sum(int(index.words[i]) for i in z))
    assert max(words[1])<=cap and all(len(z)<=10 for group in out for z in group)
    return out,words,pools


def aggregate(rows):
    ids = np.array([row[0] for row in rows])
    rec = dict(n=len(rows),dialogs=len(set(ids)),
               in_pool=np.array([r[4] for r in rows],dtype=int).sum(axis=0).tolist())
    for b,key in enumerate(("ten","cap_F_words")):
        y = np.array([r[2][b] for r in rows],dtype=int)
        col = np.asarray([y[:,NAMES.index(i)]-y[:,NAMES.index(j)] for i,j in PAIRS]).T
        ci = ci_table(col,ids)
        rec[key] = dict(hits=dict(zip(NAMES,map(int,y.sum(axis=0)))),
            word_sum=dict(zip(NAMES,np.array([r[3][b] for r in rows]).sum(axis=0).tolist())),
            comparisons={i+"-"+j:dict(win=int((d>0).sum()),loss=int((d<0).sum()),
                          pp=round(100*float(d.mean()),6),ci=ci[k])
                         for k,(i,j) in enumerate(PAIRS) for d in (col[:,k],)})
    return rec


def run(tag,device,refresh):
    t0 = perf_counter()
    models = [[Ensemble(TREES/f"{m}_{task}.npz") for task in "gi"] for m in ("lexical","fusion")]
    corp,items,p,v,keys,sig = prepare(tag,refresh,device)
    rows = []
    with threadpool_limits(limits=3,user_api="blas"):
        for d,(doc,qs,past,obj) in enumerate(items):
            # The loop does not inspect answer positions before all choices are frozen.
            pred = [(t,answer(z,corp.index,models)) for t,z in visible(tag,corp,qs,past,keys,v,p)]
            for t,(out,cost,pool) in pred:
                gs,strict = source.gold(tag,corp,doc,obj,t)
                if not gs:
                    continue
                hit = [[any(g<=r for g in gs) for r in choices] for choices in out]
                avail = [any(g<=r for g in gs) for r in pool]
                rows.append((d,strict,hit,cost,avail))
            if (d+1)%250==0:
                print(tag,d+1,len(rows),round(perf_counter()-t0,1),flush=True)
    obj = dict(embeddings=sig,all=aggregate(rows),strict=aggregate([r for r in rows if r[1]]))
    expected = json.loads((ROOT/"cross_corpus"/f"{tag}.json").read_text(encoding="utf8"))
    for k in ("all","strict"):
        assert obj[k]["n"]==expected[k]["n"]
        for b in ("ten","cap_F_words"):
            for s in ("D","I","M","G","E","F"):
                name = s if s in ("E","F") else "O."+s
                assert obj[k][b]["hits"][name]==expected[k][b]["hits"][s],(tag,k,b,s)
                assert obj[k][b]["word_sum"][name]==expected[k][b]["word_sum"][s]
        print(tag,k,obj[k]["cap_F_words"]["hits"],flush=True)
    corp.lookup.cache_clear()
    return obj


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    p = argparse.ArgumentParser()
    p.add_argument("--dataset",choices=("quac","coqa","both"),default="both")
    p.add_argument("--device",choices=("auto","cuda","cpu"),default="auto")
    p.add_argument("--write",action="store_true")
    p.add_argument("--refresh",action="store_true")
    args = p.parse_args()
    for tag in ("quac","coqa"):
        if args.dataset not in ("both",tag):
            continue
        result = run(tag,args.device,args.refresh)
        path = HERE/(tag+".json")
        if args.write:
            path.write_bytes((json.dumps(result,indent=2)+"\n").encode())
        else:
            assert json.loads(path.read_text(encoding="utf8"))==result
            print("PASS",tag)
