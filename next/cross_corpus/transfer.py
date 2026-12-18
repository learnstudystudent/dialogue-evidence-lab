"""Frozen transfer of MultiDoc2Dial scores. No fit on target corpora."""
from pathlib import Path
import sys
import argparse
import hashlib
import json
import string
import re
from time import perf_counter
from bisect import bisect_right
from functools import lru_cache

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent/"decision"),str(HERE.parent/"quac")]
from fit import train, weights
from retrieve import Index, Context, clip, BASE, CACHE
from evaluate import ci_table
from packing import compare
import run as qa
import numpy as np

SYSTEMS = list(BASE) + ["Bbal","Rbal","E","D","I","M","G"]
DATAHASH = "dfa367a9733ce53222918d0231d9b3bedc2b8ee831a2845f62dfc70701f2540a"


def read(dataset):
    if dataset=="quac":
        items = [(qa.body(p["context"]),a["title"],a["section_title"],p["qas"])
                 for a in qa.load_data(offline=True) for p in a["paragraphs"]]
        headings = {}
        for doc,t,s,_ in items:
            headings[doc] = min(headings.get(doc,(t,s)),(t,s))
        docs = sorted(headings,key=lambda d:(*headings[d],d))
        title = [" ".join(headings[d]) for d in docs]
        entries = [(doc,[q["question"] for q in qs],[q["orig_answer"]["text"] for q in qs],qs)
                   for doc,_,_,qs in items]
    elif dataset=="coqa":
        raw = (HERE.parent/"coqa/.cache/coqa-dev-v1.0.json").read_bytes()
        assert hashlib.sha256(raw).hexdigest()==DATAHASH
        items = json.loads(raw)["data"]
        docs = sorted(set(row["story"] for row in items))
        title = [""]*len(docs)
        entries = [(t["story"],[q["input_text"] for q in t["questions"]],
                    [a["input_text"] for a in t["answers"]],t) for t in items]
    else:
        raise ValueError(dataset)
    return docs,title,entries


class Corpus:
    def __init__(self,docs,titles):
        self.docs = docs
        self.idx = {d:i for i,d in enumerate(docs)}
        self.bounds = [list(qa.split(d,False)) for d in docs]
        self.index = Index(((i,j),j,titles[i],d[a:b]) for i,d in enumerate(docs)
                           for j,(a,b) in enumerate(self.bounds[i]))
        self.all_text = "\0".join(docs)
        assert self.all_text.count("\0")==len(docs)-1
        self.start = np.r_[0,np.cumsum([1+len(d) for d in docs[:-1]])].tolist()

    def locate(self,d,ref,coqa):
        lo,raw = (ref["span_start"],ref["span_text"]) if coqa else (ref["answer_start"],ref["text"])
        hi = lo+len(raw)
        if (lo<0 or not raw.strip() or (coqa and hi!=ref["span_end"]) or d[lo:hi]!=raw
            or (not coqa and raw.strip()==qa.NA)):
            return frozenset()
        return self.group(self.idx[d],lo,raw)

    def group(self,i,lo,raw):
        a = lo+len(raw)-len(raw.lstrip())
        b = lo+len(raw.rstrip())
        return frozenset(self.index.docs[i][j] for j,(l,r) in enumerate(self.bounds[i]) if r>a and l<b)

    @lru_cache(maxsize=8192)
    def lookup(self,raw):
        if not raw.strip() or raw.strip()==qa.NA or "\0" in raw:
            return None
        pos = self.all_text.find(raw)
        if pos<0 or self.all_text.find(raw,pos+1)>=0:
            return None
        i = bisect_right(self.start,pos)-1
        return min(self.group(i,pos-self.start[i],raw))

    def balanced(self,s):
        doc = self.index.docs[self.index.doc[s]]
        start = max(0,min(len(doc)-10,int(self.index.pos[s])-4))
        return tuple(doc[start:start+10])


def norm(raw):
    low = raw.strip().lower()
    v = low.translate(str.maketrans("","",string.punctuation))
    return " ".join(re.sub(r"\b(?:a|an|the)\b"," ",v).split()) or low


def gold(dataset,corp,doc,obj,t):
    if dataset=="quac":
        refs = obj[t]["answers"]
        gs = [corp.locate(doc,r,False) for r in refs]
        return {g for g in gs if g},bool(gs and all(gs) and len(set(gs))==1)
    a = obj["answers"][t]
    raw = a["span_text"].strip()
    answer = a["input_text"]
    g = corp.locate(doc,a,True)
    if not g or norm(answer) in ("","unknown") or a["turn_id"]!=obj["questions"][t]["turn_id"]:
        return set(),False
    others = [ls[t] for ls in obj["additional_answers"].values() if len(ls)>t]
    same = len(others)==3 and doc.find(raw,doc.find(raw)+1)==-1
    for other in others:
        q = other["input_text"]
        same &= (norm(q) not in ("unknown","") and norm(q)==norm(answer)
                 and other["turn_id"]==a["turn_id"])
        if not (other["span_start"]==other["span_end"]==-1 and not other["span_text"].strip()):
            same &= corp.locate(doc,other,True)==g
    return {g},bool(same)


def visible(corp,qs,past,dataset):
    ctx = Context(corp.index)
    out = []
    for i,q in enumerate(qs):
        if i:
            ctx.add(False,past[i-1])
        p = ctx.add(True,q)
        if not i:
            continue
        raw = p["selected"][:len(BASE)]
        raw_answer = past[i-1]
        anchor = None if dataset=="coqa" and norm(raw_answer)=="unknown" else corp.lookup(raw_answer)
        idx = list(BASE).index
        extra = [corp.balanced(raw[idx("B")][0]),corp.balanced(raw[idx("R3")][0]),
                 corp.balanced(anchor) if anchor is not None else raw[idx("F")]]
        p["ten"] = raw+extra
        p["limited"] = [clip(r,corp.index.words,p["cap"]) for r in p["ten"]]
        p["exact"] = int(anchor is not None)
        out.append(p)
    return out


def batch_predict(corp,batch,models):
    x = np.concatenate([p["x"] for p,_ in batch])
    group,item = weights(models[0],x,8),weights(models[1],x[x[:,0]==1],4)
    del x
    a,z = 0,0
    for p,where in batch:
        ids = p["ids"]
        n,ng = len(ids),len(p["x"])
        w = np.zeros((n,3),dtype=np.int64)
        w[np.arange(3)<p["run"][:,None]] = group[z:z+ng]
        cost = corp.index.words[ids]
        outputs = []
        for tag,cap in [("ten",None),("limited",p["cap"])]:
            chosen = compare(w,item[a:a+n],cost,10,cap)
            preds = list(p[tag])+[tuple(ids[m]) for m in chosen.values()]
            assert len(preds)==len(SYSTEMS)
            assert all(len(set(r))==len(r)<=10 for r in preds)
            costs = [sum(int(corp.index.words[j]) for j in r) for r in preds]
            assert cap is None or max(costs)<=cap
            outputs.append((preds,costs))
        yield where,p["exact"],outputs
        a,z = a+n,z+ng
    assert len(group)==z and len(item)==a


def block(rows):
    n = len(rows)
    cluster = np.asarray([r[0] for r in rows])
    result = {"n":n,"dialogs":len(set(cluster)),"unique_previous":int(sum(r[1] for r in rows))}
    for j,tag in enumerate(["ten","cap_F_words"]):
        y = np.array([r[3][j][0] for r in rows],dtype=np.int64)
        spend = np.array([r[3][j][1] for r in rows])
        others = [s for s in SYSTEMS if s!="D"]
        diff = y[:,SYSTEMS.index("D"),None]-y[:,[SYSTEMS.index(s) for s in others]]
        ci = ci_table(diff,cluster)
        record = result[tag] = dict(hits=dict(zip(SYSTEMS,map(int,y.sum(axis=0)))),
            word_sum=dict(zip(SYSTEMS,map(int,spend.sum(axis=0)))),D_against={})
        for i,s in enumerate(others):
            d = diff[:,i]
            record["D_against"][s] = dict(win=int((d>0).sum()),loss=int((d<0).sum()),
                net=int(d.sum()),pp=round(float(d.mean())*100,6),ci_dialogue=ci[i])
        record["I_against"] = {}
        targets = ("E","F","B5","M","G")
        extra = y[:,SYSTEMS.index("I"),None]-y[:,[SYSTEMS.index(s) for s in targets]]
        for i,interval in enumerate(ci_table(extra,cluster)):
            d = extra[:,i]
            record["I_against"][targets[i]] = dict(win=int((d>0).sum()),loss=int((d<0).sum()),
                net=int(d.sum()),pp=round(float(d.mean())*100,6),ci_dialogue=interval)
    return result


def run(dataset,models):
    start = perf_counter()
    docs,titles,items = read(dataset)
    corpus = Corpus(docs,titles)
    rows = []
    for offset in range(0,len(items),25):
        batch = []
        for d in range(offset,min(len(items),offset+25)):
            doc,questions,past,_ = items[d]
            assert len(questions)==len(past)
            batch.extend((p,(d,t)) for t,p in enumerate(visible(corpus,questions,past,dataset),1))
        for (d,t),unique,outputs in batch_predict(corpus,batch,models):
            doc,_,_,obj = items[d]
            gs,strict = gold(dataset,corpus,doc,obj,t)
            if not gs:
                continue
            scored = [([any(g.issubset(r) for g in gs) for r in choices],cost)
                      for choices,cost in outputs]
            rows.append((d,unique,strict,scored))
        if (offset+25)%250==0:
            print(dataset,offset+25,len(rows),round(perf_counter()-start,2),flush=True)
    result = dict(all=block(rows),strict=block([r for r in rows if r[2]]),
                  docs=len(docs),sentences=corpus.index.n)
    if dataset=="quac":
        assert result["all"]["n"]==4935 and result["strict"]["n"]==1197
        assert [result["all"]["ten"]["hits"][k] for k in ("W","F","E")]==[3352,3556,4015]
    else:
        assert result["all"]["n"]==7418 and result["strict"]["n"]==2588
        assert result["strict"]["unique_previous"]==1014
        assert [result["strict"]["ten"]["hits"][k] for k in ("W","F")]==[1367,1393]
    corpus.lookup.cache_clear()
    for k in ("all","strict"):
        print(dataset,k,result[k]["n"],result[k]["cap_F_words"]["hits"],flush=True)
    return result


def main():
    if not __debug__:
        raise RuntimeError("run with assertions")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    p.add_argument("--dataset",choices=["both","quac","coqa"],default="both")
    args = p.parse_args()
    ref = json.loads((HERE.parent/"decision/results.json").read_text(encoding="utf8"))
    models = []
    for task in "gi":
        model,stats = train(task,list(range(4)))
        assert stats==ref["training"]["folds"]["all"][task]
        models.append(model)
    # Guard against silent changes to the fitted scores.
    for f in range(4):
        with np.load(CACHE/f"validation_{f}.npz",allow_pickle=False) as z:
            x = z["x"]
        for task,m,a,inv in (("g",models[0],x,8),("i",models[1],x[x[:,0]==1],4)):
            digest = hashlib.sha256(weights(m,a,inv).astype("<i8").tobytes()).hexdigest()
            assert digest==ref["training"]["folds"]["all"]["scores"][str(f)+task]
    for k in ("quac","coqa"):
        if args.dataset not in ("both",k):
            continue
        out = run(k,models)
        path = HERE/(k+".json")
        if args.write:
            path.write_bytes((json.dumps(out,indent=2)+"\n").encode())
        else:
            assert out==json.loads(path.read_text(encoding="utf8"))
            print("PASS",k)


if __name__=="__main__":
    main()
