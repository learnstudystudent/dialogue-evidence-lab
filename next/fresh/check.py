"""Independent key, cost, annotation, lexical replay and bootstrap checks.

Shares only the upstream feature implementations, base ranking, integer trees,
original solver and E5 vectors. Neither experiment.py nor predict.py is imported.
"""
from __future__ import annotations
import ast
from collections import Counter,defaultdict
from hashlib import sha256
import json
import re
import sys
from types import SimpleNamespace
from time import perf_counter
import numpy as np
from source import ROOT,HERE,CACHE,verified
import lock
sys.path.insert(0,str(ROOT/"fusion_transfer"))
import run_transfer as ft
import retrieve
ft.encoder.CACHE=CACHE
NAMES=["O.D","O.I","O.M","O.G","X.D","X.I","X.M","X.G"]+list(retrieve.BASE)


def cuts(raw):
    boundary=re.compile("([.!?][\\\"'\\)\\]}’”]*)(?:\\s+|$)")
    old=0
    result=[]
    for m in boundary.finditer(raw):
        if raw[old:m.end(1)].strip():
            result.append(raw[old:m.end(1)].strip())
        old=m.end()
    if raw[old:].strip():
        result.append(raw[old:].strip())
    return result


def cost(text):
    return len(re.findall("[a-z0-9]+",text.lower()))


def reconstruct(dev,raw):
    corpus={}
    received=defaultdict(set)
    for rec in reversed(raw):
        key=rec["conv_id"],int(rec["turn_id"])
        assert rec["question"].split(" [SEP] ")==dev[key[0]]["turns"][key[1]-1]["context"]
        for ctx in reversed(rec["ctxs"]):
            pid=ctx["id"]
            body=ast.literal_eval(ctx["text"])
            title=ctx["title"].replace(" [SEP] "," ")
            received[key[1]].add(pid)
            assert (body,title)==corpus.setdefault(pid,(body,title))
    docs=sorted(corpus,key=lambda t:(t.rsplit(":",1)[0],int(t.rsplit(":",1)[1])))
    rows=[]
    for pid in docs:
        raw,heading=corpus[pid]
        rows.extend((pid,i,heading,s) for i,s in enumerate(cuts(raw)))
    return rows,received


def vectors(name,strings,kind,expected):
    a=np.load(CACHE/(name+".npy"),allow_pickle=False)
    assert expected["signature"]==ft.encoder.cache_signature(strings,kind,False)
    assert expected["vector_sha256"]==sha256(a.tobytes()).hexdigest()
    return a


def choices(old,new,idx,models,other_limit=None):
    own=old["cap"]
    if other_limit is not None:
        old=dict(old,cap=other_limit)
        new=dict(new,cap=other_limit)
    f=old["selected"][list(retrieve.BASE).index("F")]
    out,word,pool=ft.answer((old,new,f,f),idx,models)
    assert own==sum(idx.words[i] for i in f)
    all_modes=[]
    for i,limit in enumerate((None,old["cap"])):
        sel=out[i][:8]
        for row in old["selected"][:len(retrieve.BASE)]:
            selected=[]
            remaining=limit
            for item in row:
                if remaining is None or idx.words[item]<=remaining:
                    selected.append(int(item))
                    if remaining is not None:
                        remaining-=int(idx.words[item])
            sel.append(frozenset(selected))
        assert sel[NAMES.index("F")]==out[i][-1]
        spent=[sum(int(idx.words[a]) for a in s) for s in sel]
        assert spent[:8]==word[i][:8]
        assert limit is None or max(spent)<=limit
        all_modes.append((limit,sel,spent,pool))
    return all_modes


def replay(dev,raw,base):
    rows,received=reconstruct(dev,raw)
    utterances=list(dict.fromkeys(s for ex in dev.values() for t in ex["turns"] for s in t["context"]))
    vectors_p=vectors("sentences",[h+" "+s for pid,j,h,s in rows],"passage",base["passages"])
    query=vectors("turns",utterances,"query",base["utterances"])
    vectors_q=np.vstack((query,np.zeros(query.shape[1]))).astype(float)
    table={s:i for i,s in enumerate(utterances)}
    assert "" not in table
    table[""]=len(table)
    trees=[[ft.Ensemble(ft.TREES/f"{m}_{task}.npz") for task in "gi"] for m in ("lexical","fusion")]
    results=defaultdict(dict)
    available=set()
    libraries={}
    max_delta=0.
    count=0
    for until in sorted(received):
        available.update(received[until])
        libraries[until]=frozenset(available)
        use=[i for i,r in enumerate(rows) if r[0] in available]
        keys=[rows[i][:2] for i in use]
        pos={p:i for i,p in enumerate(dict.fromkeys(pid for pid,j in keys))}
        idx=retrieve.Index(((pos[pid],j),j,h,s) for pid,j,h,s in (rows[i] for i in use))
        corp=SimpleNamespace(index=idx,lookup=lambda _:None)
        passages=vectors_p[use].astype(float)
        def save(key,name,choice):
            cap,sel,word,pool=choice
            action=[sorted(keys[i] for i in s) for s in sel]
            pool=[sorted(keys[i] for i in s) for s in pool]
            assert name not in results[key]
            results[key][name]=(cap,word,action,pool)
        for cid,item in dev.items():
            if until>len(item["turns"]):
                continue
            end=len(item["turns"]) if until==1 else until
            history=item["turns"][end-1]["context"]
            qs=history[::2]
            original=history[1::2]
            assert len(qs)==end
            for kind in (["blank","static"] if until==1 else ["rolling"]):
                past=[""]*(end-1) if kind=="blank" else original
                lexical=retrieve.Context(idx)
                lexical.add(True,qs[0])
                for j,(old,new,_,_) in ft.visible("fresh",corp,qs,past,table,vectors_q,passages):
                    lexical.add(False,past[j-1])
                    separate=lexical.add(True,qs[j])
                    turn=j+1
                    if until!=1 and turn!=until:
                        continue
                    for name in ("ids","rows","run","cap"):
                        np.testing.assert_array_equal(old[name],separate[name])
                    max_delta=max(max_delta,float(np.abs(old["x"]-separate["x"]).max()))
                    for model in trees[0]:
                        assert np.array_equal(model.score(old["x"]),model.score(separate["x"]))
                    count+=1
                    key=cid,turn
                    raw_result,scored=choices(separate,new,idx,trees)
                    save(key,kind+".ten",raw_result)
                    save(key,kind+".F",scored)
                    if kind=="static":
                        b=results[key]["blank.F"][0]
                        save(key,"static.blankF",choices(separate,new,idx,trees,b)[1])
        print("audit library",until,len(keys),count,flush=True)
    sig=sha256()
    for k,group in sorted(results.items()):
        for name,stuff in sorted(group.items()):
            sig.update(json.dumps([k,name,*stuff],ensure_ascii=False,separators=(",",":")).encode("utf8")+b"\n")
    assert len(results)==416 and count==3*416
    return results,libraries,dict(noninitial=len(results),feature_checks=count,lexical_max_abs_error=max_delta,
                                   prediction_sha256=sig.hexdigest())


def check():
    timer=perf_counter()
    original=json.loads((HERE/"results.json").read_bytes())
    assert lock.require()==original["lock_sha256"]
    dev=verified("dev.json")
    with ft.threadpool_limits(limits=3,user_api="blas"):
        results,libs,out=replay(dev,verified("bm25_dev.json"),original["embeddings"])
    assert out["prediction_sha256"]==original["prediction_sha256"]
    ids=sorted(dev)
    draws=np.random.Generator(np.random.PCG64(20261216)).integers(0,len(ids),(10000,len(ids)))
    freq=np.asarray([np.bincount(row,minlength=len(ids)) for row in draws],dtype=np.int64)
    details={}
    for mode,summary in original["results"].items():
        y=[]
        flags=[]
        allwords=[]
        allsentences=[]
        dialog=[]
        for (cid,t),all_cases in sorted(results.items()):
            groups=[]
            for annot in dev[cid]["turns"][t-1]["labels"]:
                pieces={e["passage_id"]:cuts(e["passage_text"]) for e in annot["evidence"]}
                if pieces:
                    groups.append(pieces)
            if not groups:
                continue
            cap,words,sel,pools=all_cases[mode]
            library=libs[t if mode.startswith("rolling") else 1]
            present=[set(g)<=library for g in groups]
            fits=[sum(map(len,g.values()))<=10 and
                  (cap is None or sum(cost(s) for para in g.values() for s in para)<=cap) for g in groups]
            def complete(g,chosen):
                return all(sum(k==a for k,j in chosen)==len(rows) for a,rows in g.items())
            feasible=[g for g,p,f in zip(groups,present,fits) if p and f]
            flags.append([any(present),any(fits),bool(feasible)]+
                         [any(complete(g,pool) for g in feasible) for pool in pools])
            y.append([any(complete(g,selection) for g in groups) for selection in sel])
            dialog.append(ids.index(cid))
            allwords.append(words)
            allsentences.append(list(map(len,sel)))
        assert len(y)==399
        for a,b in [(y,"hits"),(allwords,"word_sum"),(allsentences,"sentence_sum")]:
            assert dict(zip(NAMES,map(int,np.asarray(a).sum(0))))==summary[b]
        assert list(map(int,np.asarray(flags).sum(0)))==list(summary["reachable"].values())
        observations=np.asarray(y,dtype=np.int64)
        sizes=np.bincount(dialog)
        for key,stats in summary["comparisons"].items():
            pos,neg=key.split("-")
            d=observations[:,NAMES.index(pos)]-observations[:,NAMES.index(neg)]
            assert int((d>0).sum())==stats["win"] and int((d<0).sum())==stats["loss"]
            clustered=np.bincount(dialog,weights=d).astype(np.int64)
            ci=100*(freq@clustered)/(freq@sizes)
            assert np.percentile(ci,[2.5,97.5]).round(6).tolist()==stats["ci_dialog"]
        details[mode]=len(summary["comparisons"])
    out.update(checked_comparisons=details,checked_systems=len(NAMES),
               checked_masks=len(results)*len(details)*len(NAMES))
    print("Audit time",round(perf_counter()-timer,1))
    return out


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--write",action="store_true")
    obj=check()
    p=HERE/"audit.json"
    if parser.parse_args().write:
        assert not p.exists()
        p.write_bytes((json.dumps(obj,indent=2)+"\n").encode("utf8"))
    else:
        assert json.loads(p.read_bytes())==obj
    print("PASS",obj)
