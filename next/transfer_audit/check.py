"""Read-only, post hoc transfer audit. Existing data, frozen vectors and numeric trees only."""
from pathlib import Path
import argparse
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
import json
import re
from string import punctuation
import sys
from time import perf_counter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.dont_write_bytecode = True
sys.path[:0] = [str(ROOT/x) for x in ("use","decision","fusion")]
from trees import Ensemble
from features import Context
from retrieve import Index
from packing import compare,solve
import numpy as np
from threadpoolctl import threadpool_limits

SOURCE = {"quac": ("val_v0.2.json","09e622916280ba04c9352acb1bc5bbe80f11a2598f6f34e934c51d9e6570f378"),
          "coqa": ("coqa-dev-v1.0.json","dfa367a9733ce53222918d0231d9b3bedc2b8ee831a2845f62dfc70701f2540a")}
HEADS = ["O."+k for k in "DIMG"] + ["X."+k for k in "DIMG"] + ["E","F","Xrestricted","Enear"]
BUDGETS = ("ten","cap_F_words")
ROUND = 20261216
TERMINAL = re.compile(r"""[.!?]["')\]}’”]*(?=\s)""")
WORD = re.compile("[a-z0-9]+")
DROP = str.maketrans("","",punctuation)


def norm(s):
    s = s.lower().strip()
    return " ".join(re.sub(r"\b(the|an|a)\b"," ",s.translate(DROP)).split()) or s


def portions(text):
    a = 0
    for b in [m.end() for m in TERMINAL.finditer(text)]+[len(text)]:
        while a<b and text[a].isspace():
            a += 1
        z = b
        while a<z and text[z-1].isspace():
            z -= 1
        if z>a:
            yield a,z
        a = b


def read(tag):
    filename,signature = SOURCE[tag]
    buf = (ROOT/tag/".cache"/filename).read_bytes()
    assert sha256(buf).hexdigest()==signature
    rows = json.loads(buf)["data"]
    items = []
    headings = {}
    for story in rows:
        if tag=="coqa":
            doc = story["story"]
            headings[doc] = ()
            qs = [q["input_text"] for q in story["questions"]]
            answers = [a["input_text"] for a in story["answers"]]
            items.append((doc,qs,answers,story,doc))
        else:
            for section in story["paragraphs"]:
                raw = section["context"].rstrip()
                assert raw.endswith("CANNOTANSWER")
                doc = raw[:-len("CANNOTANSWER")].rstrip()
                heading = story["title"],story["section_title"]
                headings[doc] = min(heading,headings.get(doc,heading))
                qs = section["qas"]
                items.append((doc,[q["question"] for q in qs],
                              [q["orig_answer"]["text"] for q in qs],qs,story["title"]))
    docs = sorted(headings,key=lambda d:(headings[d],d))
    passages,records,spans,starts,first = [],[],{},[],{}
    offset = 0
    for i,d in enumerate(docs):
        starts.append(offset)
        offset += len(d)+1
        first[d] = len(records)
        spans[d] = list(portions(d))
        title = " ".join(headings[d])
        for j,(l,r) in enumerate(spans[d]):
            passages.append((title+" " if title else "")+d[l:r])
            records.append(((i,j),j,title,d[l:r]))
    keys = {}
    stats = Counter(dialogues=len(items),documents=len(docs),sentences=len(records),blank_q=0,blank_a=0)
    for _,qs,ans,_,_ in items:
        assert len(qs)==len(ans) and all(isinstance(s,str) for s in qs+ans)
        for i,q in enumerate(qs):
            if i:
                keys.setdefault(ans[i-1],len(keys))
            keys.setdefault(q,len(keys))
            stats["turns"] += 1
            stats["blank_q"] += not q.strip()
            stats["blank_a"] += not ans[i].strip()
    return items,docs,spans,starts,first,records,passages,keys,stats


def vector(tag,key,texts):
    base = ROOT/"fusion_transfer/.cache"
    note = json.loads((base/(tag+"_"+key+".json")).read_bytes())
    sig = note["signature"]
    assert sig["revision"]=="ffb93f3bd4047442299a41ebb6fa998a38507c52"
    assert sig["kind"]=={"p":"passage","q":"query"}[key] and sig["count"]==len(texts)
    assert sig["encoder_sha256_lf"]==sha256((ROOT/"dense/encoder.py").read_bytes().replace(b"\r\n",b"\n")).hexdigest()
    h = sha256()
    for s in texts:
        raw = s.encode("utf8")
        h.update(len(raw).to_bytes(8,"little")+raw)
    assert h.hexdigest()==sig["input_sha256"]
    x = np.load(base/(tag+"_"+key+".npy"),allow_pickle=False)
    assert x.shape==(len(texts),384) and np.isfinite(x).all()
    assert sha256(x.tobytes()).hexdigest()==note["vector_sha256"]
    assert note["vector_sha256"]==json.loads((ROOT/"fusion_transfer"/(tag+".json")).read_bytes())["embeddings"][key]["hash"]
    return x.astype(np.float64)


def locate(doc,bounds,first,start,raw):
    if not raw.strip() or start<0 or doc[start:start+len(raw)]!=raw:
        return None
    l,r = start+len(raw)-len(raw.lstrip()),start+len(raw.rstrip())
    group = [i for i,(a,b) in enumerate(bounds) if a<r and b>l]
    if not group or bounds[group[0]][0]>l or bounds[group[-1]][1]<r:
        return None
    return frozenset(first+j for j in group)


def judge(tag,doc,info,t,bounds,first,stats):
    if tag=="quac":
        valid = []
        answers = info[t]["answers"]
        for a in answers:
            if a["text"].strip()=="CANNOTANSWER":
                stats["unknown_references"] += 1
                continue
            g = locate(doc,bounds,first,a["answer_start"],a["text"])
            if g:
                valid.append(g)
            else:
                stats["invalid_references"] += 1
        return set(valid),len(valid)==len(answers) and len(set(valid))==1
    a = info["answers"][t]
    raw = a["input_text"].strip().lower()
    def reference(a):
        if a["span_start"]+len(a["span_text"])!=a["span_end"]:
            return None
        return locate(doc,bounds,first,a["span_start"],a["span_text"])
    assert a["turn_id"]==info["questions"][t]["turn_id"]
    g = reference(a)
    text = norm(raw)
    if g and raw not in ("","unknown"):
        stats["literal_eligible"] += 1
        if text in ("","unknown"):
            stats["normalized_extra_rejections"] += 1
    if text in ("","unknown"):
        stats["unknown_or_blank"] += 1
        return set(),False
    if g is None:
        stats["invalid_reference"] += 1
        return set(),False
    quote = a["span_text"].strip()
    if doc.find(quote,1+doc.find(quote))>=0:
        stats["ambiguous"] += 1
        return {g},False
    others = [v[t] for v in info["additional_answers"].values() if t<len(v)]
    if len(others)!=3 or any(x["turn_id"]!=a["turn_id"] for x in others):
        stats["missing_extra"] += 1
        return {g},False
    if any(norm(x["input_text"])!=text for x in others):
        stats["answer_disagreement"] += 1
        return {g},False
    for x in others:
        if not x["span_text"].strip() and x["span_start"]==x["span_end"]==-1:
            continue
        if reference(x)!=g:
            stats["reference_disagreement"] += 1
            return {g},False
    return {g},True


def previous_lookup(s,docs,spans,first,starts,whole,tag):
    if not s.strip() or s.strip()=="CANNOTANSWER" or (tag=="coqa" and norm(s)=="unknown"):
        return None
    assert "\x00" not in s
    at = whole.find(s)
    if at<0 or whole.rfind(s)!=at:
        return None
    idx = bisect_right(starts,at)-1
    doc = docs[idx]
    return min(locate(doc,spans[doc],first[doc],at-starts[idx],s))


def reference_f(ctx,index):
    # A separate reconstruction using the raw score vector and explicit document coordinates.
    vals = ctx.b
    kth = np.partition(vals,-12)[-12]
    idx = np.flatnonzero(vals>=kth-1e-9)
    order = sorted(map(int,idx),key=lambda j:(-round(float(vals[j]),10),j))
    result = []
    for i in order:
        for j in range(i,min(index.n,i+3)):
            if index.doc[j]==index.doc[i] and j not in result:
                result.append(j)
            if len(result)==10:
                return tuple(result)
    raise AssertionError("F did not fill")


def masked(xs,cap,word):
    chosen = []
    for j in xs:
        if word[j]<=cap:
            chosen.append(j)
            cap -= int(word[j])
    return frozenset(chosen)


def evaluate(old,new,rank,anchor,index,model):
    cap = int(index.words[list(rank)].sum())
    assert cap==old["cap"]==new["cap"] and tuple(new["selected"][2])==rank
    pools = [frozenset(map(int,p["ids"])) for p in (old,new)]
    assert pools[0]<=pools[1]
    if anchor is None:
        e = near = rank
    else:
        items = index.docs[index.doc[anchor]]
        a = max(0,min(len(items)-10,int(index.pos[anchor])-4))
        e = items[a:a+10]
        assert anchor in e and len(e)==min(len(items),10)
        near = sorted(e,key=lambda i:(abs(i-anchor),i<anchor))
    val = [{},{}]
    for arm,p in zip(("O","X"),(old,new)):
        ids,x = p["ids"],p["x"]
        costs = index.words[ids]
        data = x[:,:79] if arm=="O" else x
        wg = np.zeros((len(ids),3),dtype=np.int64)
        pos = (p["rows"][:,1],p["rows"][:,1]-p["rows"][:,0])
        wg[pos] = model[arm+"g"].score(data)
        wi = model[arm+"i"].score(data[x[:,0]==1])
        if arm=="O":
            alt = np.zeros_like(wg)
            alt[pos] = model["Xg"].score(x)
        for j,b in enumerate((None,cap)):
            for k,mask in compare(wg,wi,costs,10,b).items():
                val[j][arm+"."+k] = frozenset(map(int,ids[mask]))
            if arm=="O":
                rows,_ = solve(alt,costs,10,b)
                val[j]["Xrestricted"] = frozenset(map(int,ids[rows]))
    allrows,allcost = [],[]
    for j,m in enumerate(val):
        m["F"] = frozenset(rank)
        for k,z in (("E",e),("Enear",near)):
            m[k] = masked(z,cap,index.words) if j else frozenset(z)
        choices = [m[h] for h in HEADS]
        costs = [sum(int(index.words[i]) for i in s) for s in choices]
        assert all(len(s)<=10 for s in choices) and (not j or max(costs)<=cap)
        allrows.append(choices)
        allcost.append(costs)
    return pools,allrows,allcost,cap


def draw(diff,clusters):
    names = {}
    idx = [names.setdefault(x,len(names)) for x in clusters]
    sums = np.zeros((len(names),diff.shape[1]),dtype=np.int64)
    np.add.at(sums,np.asarray(idx),diff)
    sizes = np.bincount(idx)
    rng = np.random.default_rng(ROUND)
    results = []
    for k in range(0,10000,100):
        pick = rng.integers(0,len(sizes),size=(100,len(sizes)))
        results.append(100*sums[pick].sum(axis=1)/sizes[pick].sum(axis=1)[:,None])
    return np.quantile(np.concatenate(results),[0.025,0.975],axis=0).T.round(6).tolist()


def summarize(tag,cohort,records):
    ref = json.loads((ROOT/"fusion_transfer"/(tag+".json")).read_bytes())[cohort]
    cross = json.loads((ROOT/"cross_corpus"/(tag+".json")).read_bytes())[cohort]
    n = len(records)
    dialogs,articles,prefix,strict,hit,cost,contain,legal,unique,normalized = zip(*records)
    assert n==ref["n"]==cross["n"]
    assert len(set(dialogs))==ref["dialogs"]==cross["dialogs"]
    assert sum(unique)==cross["unique_previous"]
    pool = np.asarray(contain,dtype=int)
    assert pool.sum(axis=0).tolist()==ref["in_pool"]
    result = dict(n=n,dialogues=len(set(dialogs)),articles=len(set(articles)),
                  repeated_prefix=n-len(set(prefix)),repeated_normalized=n-len(set(normalized)),
                  unique_previous=sum(unique),contains_group=pool.sum(axis=0).tolist(),
                  feasible_in_pool=np.asarray(legal,dtype=int).sum(axis=0).tolist())
    pairs = [("X.D","O.D"),("Xrestricted","O.D"),("X.D","Xrestricted"),("X.D","X.I"),
             ("X.D","X.M"),("X.D","X.G"),("X.D","Enear"),("Enear","E"),("X.I","O.I")]
    for j,b in enumerate(BUDGETS):
        y = np.asarray(hit,dtype=int)[:,j,:]
        budget = np.asarray(cost,dtype=int)[:,j,:]
        hits = dict(zip(HEADS,y.sum(axis=0).tolist()))
        words = dict(zip(HEADS,budget.sum(axis=0).tolist()))
        for k in HEADS[:10]:
            assert hits[k]==ref[b]["hits"][k] and words[k]==ref[b]["word_sum"][k],(tag,cohort,b,k)
        for k in ("D","I","M","G","E","F"):
            z = k if k in ("E","F") else "O."+k
            assert hits[z]==cross[b]["hits"][k] and words[z]==cross[b]["word_sum"][k]
        available = np.asarray(legal if j else contain,dtype=bool)
        comparisons = {}
        col = np.column_stack([y[:,HEADS.index(i)]-y[:,HEADS.index(h)] for i,h in pairs])
        intervals1,intervals2 = draw(col,dialogs),draw(col,articles)
        for p,(lhs,rhs) in enumerate(pairs):
            name = lhs+"-"+rhs
            d = col[:,p]
            note = dict(win=int((d>0).sum()),loss=int((d<0).sum()),net=int(d.sum()),
                        pp=round(float(d.mean()*100),6),dialog_ci=intervals1[p],article_ci=intervals2[p])
            if name in ref[b]["comparisons"]:
                r = ref[b]["comparisons"][name]
                assert all(note[k]==r[k] for k in ("win","loss","pp")) and note["dialog_ci"]==r["ci"]
            comparisons[name] = note
        masks = {"old_available":available[:,0],"newly_available":(~available[:,0])&available[:,1],
                 "neither":~available[:,1],"prior_unique":np.asarray(unique,dtype=bool),
                 "fallback":~np.asarray(unique,dtype=bool)}
        split = {}
        for name,mask in masks.items():
            split[name] = dict(n=int(mask.sum()), **{k:int(y[mask,HEADS.index(k)].sum()) for k in ("O.D","Xrestricted","X.D","X.I","E","Enear")})
        assert split["neither"]["O.D"]==split["neither"]["X.D"]==0
        result[b] = dict(hits=hits,word_sum=words,comparisons=comparisons,slices=split)
    print(tag,cohort,n,result["cap_F_words"]["hits"],flush=True)
    return result


def audit(tag):
    start = perf_counter()
    items,docs,bounds,starts,first,rec,passages,keys,stats = read(tag)
    text = "\x00".join(docs)
    assert text.count("\x00")==len(docs)-1
    index = Index(rec)
    assert all(len(WORD.findall(s.lower()))==index.words[i] for i,(_,_,_,s) in enumerate(rec))
    p = vector(tag,"p",passages)
    q = vector(tag,"q",list(keys))
    model = {a+t:Ensemble(ROOT/"use/.cache"/(name+"_"+t+".npz"))
             for a,name in (("O","lexical"),("X","fusion")) for t in ("g","i")}
    results = []
    with threadpool_limits(limits=2,user_api="blas"):
        for d,(doc,qs,answers,details,article) in enumerate(items):
            ctx = Context(index)
            mem = np.zeros(q.shape[1])
            pending = []
            rawprefix,normprefix = [],[]
            for t,question in enumerate(qs):
                if t:
                    prev = answers[t-1]
                    ctx.add(False,prev)
                    mem = .5*mem + q[keys[prev]]
                    rawprefix.append(prev)
                    normprefix.append(norm(prev))
                rawprefix.append(question)
                normprefix.append(norm(question))
                current = q[keys[question]]
                mem = .5*mem+current
                # Two rows only, never include a later question or response in this computation.
                a,b = np.stack((current,mem))@p.T
                ctx.supply_semantic_queries(a,b)
                old,new = ctx.add(True,question)
                if not t:
                    continue
                rank = reference_f(ctx,index)
                anchor = previous_lookup(prev,docs,bounds,first,starts,text,tag)
                pred = evaluate(old,new,rank,anchor,index,model)
                pending.append((t,tuple(rawprefix),tuple(normprefix),pred,anchor is not None))
            # All queries for the complete dialogue are now frozen.
            for t,pfx,nfx,(pools,choices,cost,cap),unique in pending:
                groups,same = judge(tag,doc,details,t,bounds[doc],first[doc],stats)
                if not groups:
                    stats["excluded_noninitial"] += 1
                    continue
                hit = [[any(g<=out for g in groups) for out in batch] for batch in choices]
                contain = [any(g<=pool for g in groups) for pool in pools]
                ok = [g for g in groups if len(g)<=10 and sum(index.words[j] for j in g)<=cap]
                avail = [any(g<=pool for g in ok) for pool in pools]
                results.append((d,article,pfx,same,hit,cost,contain,avail,unique,nfx))
            if (d+1)%100==0:
                print(tag,d+1,len(results),round(perf_counter()-start,1),"s",flush=True)
    return dict(stats=dict(stats),all=summarize(tag,"all",results),strict=summarize(tag,"strict",[r for r in results if r[3]]))


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dataset",choices=["quac","coqa","both"],default="both")
    parser.add_argument("--write",action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("assertions required")
    for dataset in ("quac","coqa"):
        if args.dataset not in ("both",dataset):
            continue
        data = audit(dataset)
        path = HERE/(dataset+".json")
        if args.write:
            path.write_bytes((json.dumps(data,indent=2,ensure_ascii=False)+"\n").encode("utf8"))
        else:
            assert json.loads(path.read_bytes())==data
        print("PASS",dataset,flush=True)
