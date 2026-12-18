"""History stress test. Reuses trained local trees and E5, never sends text anywhere."""
from __future__ import annotations

import argparse
from collections import Counter
import gc
from hashlib import sha256
import json
from pathlib import Path
import sys
from time import perf_counter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT/d) for d in ("use","fusion","decision","dense")]
from trees import Ensemble,CACHE as TREES
import numpy as np
from threadpoolctl import threadpool_limits
import features
from fusion_data import load_matrix,md
from evaluate import ci_table
from packing import solve
import encoder

encoder.CACHE = HERE/".cache"
PROTOCOL = "b272bd75b113ff1f0eb7932a608b243350f57394555b1411d24e0f08ce3de757"
FC = ROOT/"fusion"/".cache"
DC = ROOT/"decision"/".cache"
NAMES = ("blank.O","blank.X","self.O","self.X","recorded.O","recorded.X")
BUDGETS = ("ten","shared_blank_F","own_F")
PAIRS = ((1,0),(3,2),(5,4),(2,0),(3,1),(0,4),(1,5),(2,4),(3,5))


def digest(p):
    return sha256(p.read_bytes().replace(b"\r\n",b"\n")).hexdigest()


def redact(turns):
    """For an agent turn, read its role and nothing else."""
    return tuple(t["utterance"] if t["role"]=="user" else None for t in turns)


def load_inputs():
    raw = md.data("dial_validation")["dial_data"]
    return tuple(redact(d["turns"]) for domain in sorted(raw) for d in raw[domain])


def choose(ids,run,scores,cost,own,common):
    """Select the same sets for common and own caps when the caps coincide."""
    w = np.zeros((len(ids),3),dtype=np.int64)
    w[run[:,None]>np.arange(3)] = scores
    by_cap = {}
    for cap in (None,common,own):
        if cap not in by_cap:
            keep,v = solve(w,cost,10,cap)
            by_cap[cap] = tuple(int(i) for i in ids[keep])
    return (by_cap[None],by_cap[common],by_cap[own])


def answer(pred,index,model,common,kind):
    ids,run = pred["ids"],pred["run"]
    x = pred["x"][:, :79] if kind=="O" else pred["x"]
    scores = model.score(x)
    choices = choose(ids,run,scores,index.words[ids],pred["cap"],common)
    # The fixed feedback rule examines only the shared-cap selection.
    picked = np.isin(ids,choices[1])
    cumulative = np.r_[0,picked.cumsum()]
    a,b = pred["rows"].T
    eligible = np.flatnonzero(cumulative[b+1]-cumulative[a]==b-a+1)
    if not len(eligible):
        assert not choices[1]
        return choices,()
    row = eligible[np.argmax(scores[eligible])]
    group = tuple(int(i) for i in ids[a[row]:b[row]+1])
    assert set(group)<=set(choices[1]) and 1<=len(group)<=3
    assert all(index.doc[k]==index.doc[group[0]] for k in group)
    assert np.all(np.diff(index.pos[list(group)])==1)
    return choices,group


def rank_with_blank(scores,k=20):
    if not np.any(scores):
        return list(range(k))
    return md.rank(scores,k)


def predict(streams,index,passages,bodies,models,device,clock):
    """No x, y or history from the old predictions is available to this function."""
    encoder.CACHE.mkdir(exist_ok=True)
    neural = encoder.Encoder(device)
    questions = list(dict.fromkeys(q for stream in streams for q in stream if q is not None))
    vectors = neural.encode(questions,kind="query").astype(np.float64)
    table = dict(zip(questions,vectors))
    features.rank = rank_with_blank
    choices,caps,counters = {},{},Counter()
    assert len(streams)==661 and index.n==35659
    # Batches of independent dialogues permit batched matrix products and local
    # E5 encoding of the preceding synthetic text only when actually consumed.
    with threadpool_limits(limits=4,user_api="blas"):
        for first in range(0,len(streams),96):
            batch = streams[first:first+96]
            n = len(batch)
            blank = [features.Context(index) for _ in batch]
            lexical = [md.Context(index) for _ in batch]
            hybrid = [features.Context(index) for _ in batch]
            pending = [((),()) for _ in batch]
            nb = np.zeros((n,passages.shape[1]),dtype=np.float64)
            nx = np.zeros_like(nb)
            for t in range(max(map(len,batch))):
                agents,requests,queries,syn = [],[],[],[]
                for j,stream in enumerate(batch):
                    if t>=len(stream):
                        continue
                    q = stream[t]
                    nb[j] *= .5
                    nx[j] *= .5
                    if q is None:
                        o,x = pending[j]
                        agents.append(j)
                        counters["assistant_turns"] += 1
                        counters["empty_O"] += int(not o)
                        counters["empty_X"] += int(not x)
                        # Blank, O-self and X-self use independent states.
                        blank[j].add(False,"")
                        lexical[j].add(False," ".join(bodies[z] for z in o))
                        text = " ".join(bodies[z] for z in x)
                        hybrid[j].add(False,text)
                        if text and t+1<len(stream):
                            syn.append((j,text))
                        pending[j] = ((),())
                    else:
                        qv = table[q]
                        nb[j] += qv
                        nx[j] += qv
                        queries.extend((qv,nb[j],nx[j]))
                        requests.append(j)
                if syn:
                    z = neural.encode([v for _,v in syn],kind="query").astype(np.float64)
                    for (j,_),ev in zip(syn,z,strict=True):
                        nx[j] += ev
                if not requests:
                    continue
                values = np.stack(queries)@passages.T
                for p,j in enumerate(requests):
                    key = first+j,t
                    q = batch[j][t]
                    ea,eb,ex = values[3*p:3*p+3]
                    blank[j].supply_semantic_queries(ea,eb)
                    hybrid[j].supply_semantic_queries(ea,ex)
                    ob,xb = blank[j].add(True,q)
                    os = lexical[j].add(True,q)
                    xs = hybrid[j].add(True,q)[1]
                    cap = ob["cap"]
                    assert cap==xb["cap"] and not blank[j].r.any() and blank[j].rlen==0
                    assert set(ob["ids"])<=set(xb["ids"])
                    b0,_ = answer(ob,index,models["O"],cap,"O")
                    b1,_ = answer(xb,index,models["X"],cap,"X")
                    s0,g0 = answer(os,index,models["O"],cap,"O")
                    s1,g1 = answer(xs,index,models["X"],cap,"X")
                    pending[j] = (g0,g1)
                    assert key not in choices
                    choices[key] = [b0,b1,s0,s1]
                    caps[key] = [cap,cap,os["cap"],xs["cap"]]
                    if t==0:
                        assert b0==s0 and b1==s1
                    counters["prefixes"] += 1
                del values
            del blank,lexical,hybrid
            gc.collect()
            print("answered",first+n,counters["prefixes"],"elapsed",round(perf_counter()-clock,1),flush=True)
    assert counters["prefixes"]==4496
    return choices,caps,dict(counters)


def targets(index):
    """Only now, after every decision without historical replies, access labels."""
    chats = md.data("dial_validation")["dial_data"]
    found = []
    d = 0
    for fold,domain in enumerate(sorted(chats)):
        for dialog in chats[domain]:
            seen,prev = False,None
            turns = dialog["turns"]
            for t,row in enumerate(turns):
                assert row["turn_id"]==t+1
                if row["role"]=="user":
                    continue
                assert row["role"]=="agent"
                gold = frozenset(index.ids[domain,r["doc_id"],r["id_sp"]] for r in row["references"])
                docs = {index.doc[i] for i in gold}
                if seen and t and turns[t-1]["role"]=="user" and gold:
                    assert prev
                    found.append(((d,t-1),fold,domain,gold,int(bool(prev & docs))))
                seen = True
                if docs:
                    prev = docs
            d += 1
    assert len(found)==3766 and d==661
    assert len(set(item[0] for item in found))==len(found)
    return found


def recorded(index,models,found,decisions,caps):
    """Read only the frozen control tables. Rerun both forests and the packing DP."""
    for f in range(4):
        rows = [item for item in found if item[1]==f]
        for arm in ("O","X"):
            archive = "S" if arm=="O" else "X"
            with np.load(FC/f"validation_{f}_{archive}.npz",allow_pickle=False) as z:
                x,meta,grid,ids = (z[k] for k in ("x","meta","grid","ids"))
            pred = models[arm].score(x[:,:79] if arm=="O" else x)
            scorefile = DC/f"score_all_{f}_g.npy" if arm=="O" else FC/f"score_X_{f}_g.npy"
            assert np.array_equal(pred,np.load(scorefile,allow_pickle=False))
            with np.load(FC/f"decoded_{arm}_{f}.npz",allow_pickle=False) as z:
                y,spend,count = [z[k][:,[0,4]] for k in ("y","spend","count")]
            a = b = 0
            assert len(meta)==len(rows)
            for i,(key,_,_,gold,overlap) in enumerate(rows):
                m = meta[i]
                assert (key[0]+1,overlap,len(gold))==(m[0],m[2],m[3])
                n,cap = int(m[7]),int(m[6])
                rid = ids[a:a+n]
                run,cost,members = grid[a:a+n].T
                assert np.array_equal(cost,index.words[rid])
                assert np.array_equal(members,np.isin(rid,list(gold)))
                width = int(run.sum())
                out = choose(rid,run,pred[b:b+width],cost,cap,caps[key][0])
                for j,r in enumerate((out[0],out[2])):
                    assert int(gold.issubset(r))==y[i,j]
                    assert sum(int(index.words[x]) for x in r)==spend[i,j] and len(r)==count[i,j]
                a += n
                b += width
                decisions[key].append(out)
                caps[key].append(cap)
            assert a==len(grid)==len(ids) and b==len(pred)
            del x,meta,grid,ids,pred
            gc.collect()


def summarize(index,found,decisions,caps,counters):
    domain,ids,overlap = [],[],[]
    y,words,num,caplist = [],[],[],[]
    for key,_,dom,gold,same in found:
        capsrow = caps[key]
        assert capsrow[0]==capsrow[1] and capsrow[4]==capsrow[5]
        preds = decisions[key]
        assert len(preds)==len(capsrow)==len(NAMES)
        domain.append(dom)
        ids.append(key[0])
        overlap.append(same)
        caplist.append(capsrow)
        hit,spend,count = [],[],[]
        for j in range(len(BUDGETS)):
            hit.append([int(gold.issubset(p[j])) for p in preds])
            spend.append([sum(int(index.words[x]) for x in p[j]) for p in preds])
            count.append([len(p[j]) for p in preds])
            assert all(len(set(p[j]))==len(p[j])<=10 for p in preds)
        assert max(spend[1])<=capsrow[0]
        assert all(k<=budget for k,budget in zip(spend[2],capsrow))
        y.append(hit)
        words.append(spend)
        num.append(count)
    y,words,num,caplist,ids,domain,overlap = map(np.asarray,(y,words,num,caplist,ids,domain,overlap))
    assert y[:,0,-2:].sum(axis=0).tolist()==[1852,2069]
    assert y[:,2,-2:].sum(axis=0).tolist()==[1817,2013]
    assert np.array_equal(y[:,1,:2],y[:,2,:2])
    assert len(np.unique(ids))==661 and (overlap==0).sum()==898
    slices = [("all",np.ones(len(ids),dtype=bool)),("same_doc",overlap==1),("switched",overlap==0)]
    slices += [(d,domain==d) for d in sorted(set(domain.tolist()))]
    def totals(a):
        return dict(zip(NAMES,map(int,a.sum(axis=0))))
    result = dict(protocol_lf=digest(HERE/"PROTOCOL.md"),counters=counters,by_budget={},own_cap_sum=totals(caplist))
    for j,budget in enumerate(BUDGETS):
        data = result["by_budget"][budget] = {}
        for name,mask in slices:
            arr = y[mask,j]
            rec = data[name] = dict(n=int(mask.sum()),dialogs=len(set(ids[mask])),hits=totals(arr),
                words=totals(words[mask,j]),segments=totals(num[mask,j]),comparisons={})
            pairs = PAIRS if j!=2 else ((1,0),(5,4))
            dif = np.column_stack([arr[:,i]-arr[:,h] for i,h in pairs])
            if name in ("all","same_doc","switched"):
                ci = ci_table(dif,ids[mask])
            for pos,(i,h) in enumerate(pairs):
                d = dif[:,pos]
                row = rec["comparisons"][NAMES[i]+"-"+NAMES[h]] = dict(win=int((d>0).sum()),loss=int((d<0).sum()),
                       net=int(d.sum()),pp=round(float(d.mean())*100,6))
                if name in ("all","same_doc","switched"):
                    row["ci_dialogue"] = ci[pos]
            if name=="all":
                print(budget,rec["hits"],rec["comparisons"]["blank.X-blank.O"],flush=True)
    return result


def run(device):
    start = perf_counter()
    assert digest(HERE/"PROTOCOL.md")==PROTOCOL
    models = {k:Ensemble(TREES/f"{n}_g.npz") for k,n in (("O","lexical"),("X","fusion"))}
    entries = sorted(md.md2d_entries(md.data("doc")["doc_data"]))
    index = md.Index(entries)
    passages = load_matrix("passages",[t+" "+b for _,_,t,b in entries],"passage",ROOT/"dense/.cache").astype(np.float64)
    streams = load_inputs()
    bodies = [b for _,_,_,b in entries]
    choices,caps,counters = predict(streams,index,passages,bodies,models,device,start)
    del streams,passages,bodies,entries
    found = targets(index)
    recorded(index,models,found,choices,caps)
    print("Both original controls aligned",round(perf_counter()-start,1),"s",flush=True)
    return summarize(index,found,choices,caps,counters)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--device",choices=("cuda","cpu","auto"),default="auto")
    parser.add_argument("--write",action="store_true")
    args = parser.parse_args()
    data = run(args.device)
    dest = HERE/"results.json"
    if args.write:
        dest.write_bytes((json.dumps(data,indent=2)+"\n").encode())
    else:
        assert data==json.loads(dest.read_text(encoding="utf8"))
    print("PASS")

