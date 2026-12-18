"""Read-only independent reconstruction from the two original public archives.

Does not import the original experiment, retriever, splitter or repair module.
"""
from __future__ import annotations
import argparse
import ast
from collections import Counter,defaultdict
from functools import lru_cache
import hashlib
import json
import math
from pathlib import Path
import re
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
WORDS = re.compile("[a-z0-9]+")
END = re.compile(r"""[.!?]["')\]}’”]*(?=\s+)""")
BASE = ("F","keep.strict","direct")


def read_verified(name,check):
    buf = (HERE/".cache"/name).read_bytes()
    if hashlib.sha256(buf).hexdigest()!=check:
        raise ValueError(name)
    return json.loads(buf)


def paragraphs(rows,dialogues):
    seen,source = set(),{}
    for row in rows:
        key = (row["conv_id"],int(row["turn_id"]))
        prefix = dialogues[key[0]]["turns"][key[1]-1]["context"]
        assert row["question"]==" [SEP] ".join(prefix)
        assert key not in seen
        seen.add(key)
        if key[1]>1:
            continue
        assert len(row["ctxs"])==100
        for candidate in row["ctxs"]:
            pid = candidate["id"]
            heading = candidate["title"].replace(" [SEP] "," ")
            text = ast.literal_eval(candidate["text"])
            assert (heading,text)==source.setdefault(pid,(heading,text))
    assert len(source)==24585 and len(seen)==1443
    return source


def fragments(body):
    cut = [0]+[m.end() for m in END.finditer(body)]+[len(body)]
    result = [body[a:b].strip() for a,b in zip(cut,cut[1:]) if body[a:b].strip()]
    assert result
    return result


class Corpus:
    def __init__(self,source):
        def key(pid):
            before,after = pid.rsplit(":",1)
            return before,int(after)
        self.ids = sorted(source,key=key)
        self.pid_to_num = {p:i for i,p in enumerate(self.ids)}
        postings = defaultdict(list)
        self.docs,self.cost,self.owner = [],[],[]
        lengths = []
        for i,key in enumerate(self.ids):
            title,body = source[key]
            toks = WORDS.findall(title.lower())
            start = len(self.cost)
            for line in fragments(body):
                terms = WORDS.findall(line.lower())
                sent = len(self.cost)
                self.cost.append(len(terms))
                self.owner.append(i)
                lengths.append(len(terms)+len(toks))
                for t,n in Counter(toks+terms).items():
                    postings[t].append((sent,n))
            self.docs.append(range(start,len(self.cost)))
        self.N = len(self.owner)
        norms = 1.2*(.25+.75*np.array(lengths,dtype=float)/(sum(lengths)/self.N))
        self.post = {}
        while postings:
            t,z = postings.popitem()
            rows,f = np.array(z,dtype=np.int64).T
            w = math.log1p((self.N-len(z)+.5)/(len(z)+.5))
            self.post[t] = rows,w*2.2*f/(f+norms[rows])

    def score(self,s):
        result = np.zeros(self.N)
        for token in sorted(set(WORDS.findall(s.lower()))):
            if token in self.post:
                ids,v = self.post[token]
                result[ids] += v
        return result


def order(scores,k):
    pivot = float(np.partition(scores,-k)[-k])
    candidate = np.flatnonzero(scores>=pivot-1.e-7)
    top = sorted(map(int,candidate),key=lambda x:(-round(float(scores[x]),10),x))
    return top[:k]


def plan(candidates,words,q,w):
    """Top-down independent optimisation with immutable tuples on ties."""
    utility = {i:v for i,v in candidates if v>0}
    choices = sorted(utility)
    @lru_cache(None)
    def dp(m,k,b):
        if not m or k==0:
            return 0,0,0,()
        j = choices[m-1]
        u,ns,nw,y = dp(m-1,k,b)
        sz,fee = words[j]
        if sz<=k and fee<=b:
            v,a,c,x = dp(m-1,k-sz,b-fee)
            if (v+utility[j],-a-sz,-c-fee)>(u,-ns,-nw):
                return v+utility[j],a+sz,c+fee,x+(j,)
        return u,ns,nw,y
    result = dp(len(choices),q,w)[3]
    dp.cache_clear()
    return result


def select(corpus,history,current,prev,flat):
    docs,fees,owner = corpus.docs,corpus.cost,corpus.owner
    forward = {}
    centers = order(history,10)
    for i in centers:
        for j in range(i,min(i+3,docs[owner[i]].stop)):
            forward[j] = None
    baseline = set(list(forward)[:10])
    assert len(baseline)==10
    pools = centers+order(current,5)+order(prev,5)+order(flat,3)
    pool = set()
    for i in set(pools):
        group = docs[owner[i]]
        pool.update(range(max(i-2,group.start),min(i+7,group.stop)))
    assert baseline<=pool
    touched = {owner[i] for i in pool}
    complete = [i for i in touched if all(j in pool for j in docs[i])]
    fixed = {i for i in complete if all(j in baseline for j in docs[i])}
    eligible = [(i,round(max(float(history[j]) for j in docs[i])*1e9)) for i in complete]
    costs = {i:(len(docs[i]),sum(fees[j] for j in docs[i])) for i in complete}
    cap = sum(fees[j] for j in baseline)
    a = 10-sum(costs[j][0] for j in fixed)
    b = cap-sum(costs[j][1] for j in fixed)
    improvement = plan([(i,v) for i,v in eligible if i not in fixed],costs,a,b)
    repaired = {j for i in fixed.union(improvement) for j in docs[i]}
    direct = {j for i in plan(eligible,costs,10,cap) for j in docs[i]}
    assert repaired<=pool and direct<=pool
    assert all(set(docs[i])<=repaired for i in fixed)
    choices = [baseline,repaired,direct]
    used = [sum(fees[j] for j in x) for x in choices]
    assert max(used)<=cap and max(len(x) for x in choices)<=10
    return choices,pool,used


def replay(corpus,dialogs):
    digest = hashlib.sha256()
    output = {}
    for cid,sample in sorted(dialogs.items()):
        history = np.zeros(corpus.N)
        flat = history.copy()
        last = ()
        for t,entry in enumerate(sample["turns"],1):
            seq = tuple(entry["context"])
            assert seq[:len(last)]==last
            for j in range(len(last),len(seq)):
                current = corpus.score(seq[j])
                history = history*.5+current
                flat += current
                if j%2==1:
                    prev = current
            last = seq
            if t==1:
                continue
            chosen,pool,fees = select(corpus,history,current,prev,flat)
            key = (cid,t)
            digest.update(json.dumps([key,sorted(pool),list(map(sorted,chosen)),fees],
                                     separators=(",",":")).encode()+b"\n")
            output[key] = chosen,pool,fees
    return output,digest.hexdigest()


def summarize(corpus,dialogs,outputs,source):
    method = [Counter() for _ in BASE]
    outcomes = {}
    limits = Counter()
    for key,(solutions,pool,prices) in sorted(outputs.items()):
        cid,t = key
        refs = dialogs[cid]["turns"][t-1]["labels"]
        if not any(ref["evidence"] for ref in refs):
            continue
        groups = set()
        for ref in refs:
            if not ref["evidence"]:
                continue
            ids = set()
            for e in ref["evidence"]:
                key_id = e["passage_id"]
                if key_id in source:
                    assert source[key_id][1]==e["passage_text"]
                ids.add(key_id)
            groups.add(frozenset(ids))
        limits["alternatives_"+str(len(groups))]+=1
        reachable = [set(j for p in g for j in corpus.docs[corpus.pid_to_num[p]])
                     for g in groups if all(p in corpus.pid_to_num for p in g)]
        fits = [g for g in reachable if len(g)<=10 and sum(corpus.cost[i] for i in g)<=prices[0]]
        limits["catalog"]+=bool(reachable)
        limits["catalog_and_budget"]+=bool(fits)
        limits["pool_and_budget"]+=any(g<=pool for g in fits)
        outcomes[key] = tuple(int(any(g<=x for g in reachable)) for x in solutions)
        assert outcomes[key][0]<=outcomes[key][1]
        for i,(name,x,z) in enumerate(zip(BASE,solutions,prices)):
            complete = {j for j in {corpus.owner[t] for t in x} if all(r in x for r in corpus.docs[j])}
            if i==0:
                protected = complete
            method[i].update(dict(hits=outcomes[key][i],complete_paragraphs=len(complete),
                empty=int(not x),more_paragraphs=int(len(complete)>len(protected)),
                loses_protected_paragraphs=int(not protected<=complete),sentences=len(x),words=z))
    n = len(outcomes)
    metrics={}
    for i,name in enumerate(BASE):
        m = method[i]
        metrics[name] = dict(m,avg_sentences=round(m["sentences"]/n,6),avg_words=round(m["words"]/n,6))
    cluster = defaultdict(list)
    for (cid,t),row in sorted(outcomes.items()):
        cluster[cid].append(row)
    sizes = np.array([len(rows) for rows in cluster.values()])
    counts = np.array([np.array(rows).sum(axis=0) for rows in cluster.values()])
    values = np.array(list(outcomes.values()))
    rng=np.random.default_rng(20261216)
    draw = rng.integers(0,len(cluster),(10000,len(cluster)))
    den = sizes[draw].sum(axis=1)
    totals = counts[draw].sum(axis=1)
    tests = {}
    for i,j in [(1,0),(2,0),(1,2)]:
        col = values[:,i]-values[:,j]
        sp = (totals[:,i]-totals[:,j])*100/den
        ci = np.percentile(sp,[2.5,97.5]).round(6).tolist()
        tests[BASE[i]+" minus "+BASE[j]] = dict(
            win=int((col>0).sum()),loss=int((col<0).sum()),net=int(col.sum()),
            pp=round(100*float(col.mean()),6),ci_dialog=ci,
            positive_dialogs=sum(any(r[i]>r[j] for r in rows) for rows in cluster.values()))
    return dict(n=n,dialogs=len(cluster),reachable={k:v for k,v in limits.items() if not k.startswith("alternatives_")},
        alternatives={k.split("_")[1]:v for k,v in limits.items() if k.startswith("alternatives_")},
        methods=metrics,comparisons=tests)


def audit():
    report = json.loads((HERE/"results.json").read_bytes())
    sources = report["source_sha256"]
    t = read_verified("train.json",sources["train.json"])
    b = read_verified("bm25_train.json",sources["bm25_train.json"])
    all_source = paragraphs(b,t)
    del b
    corpus = Corpus(all_source)
    assert len(corpus.ids)==report["original_paragraphs"]
    assert len(corpus.owner)==report["catalog_sentences"]
    assert sum(corpus.cost)==report["catalog_words"]
    rows,signature = replay(corpus,t)
    assert signature==report["prediction_sha256"],signature
    assert len(rows)==report["prelabel_predictions"]
    metrics = summarize(corpus,t,rows,all_source)
    assert metrics==report["results"]
    return dict(sha256=hashlib.sha256((HERE/"results.json").read_bytes()).hexdigest(),
        complete_coverage_turns=metrics["n"],all_predictions=len(rows),selections=3*len(rows),
        catalog_sentences=corpus.N,trace_sha256=signature,paired_comparisons=len(metrics["comparisons"]),
        independently_checked=True)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p = argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    args = p.parse_args()
    result = audit()
    dest = HERE/"audit.json"
    if args.record:
        with dest.open("xb") as output:
            output.write((json.dumps(result,indent=2)+"\n").encode())
    else:
        assert result==json.loads(dest.read_bytes())
    print("PASS",result)
