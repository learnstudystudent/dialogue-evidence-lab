"""Prospective cross-split strict repair with historical BM25 and no fitting."""
from __future__ import annotations

import argparse
from collections import Counter,defaultdict
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import inputs as data
import lock

qa = data.load_module("quac/run.py")
retr = data.load_module("decision/retrieve.py")
preserve = data.load_module("passage/preserve.py")
NAMES = ("F","keep.strict","direct")
PAIRS = ((1,0),(2,0),(1,2))


def segments(text):
    result = []
    cursor = 0
    for l,r in qa.split(text,False):
        assert cursor<=l<r<=len(text) and not text[cursor:l].strip()
        result.append(text[l:r])
        cursor = r
    assert result and not text[cursor:].strip()
    return tuple(result)


def make_index(catalog):
    pids = tuple(sorted(catalog,key=data.source.order))
    def entries():
        for i,pid in enumerate(pids):
            title,raw = catalog[pid]
            for j,sentence in enumerate(segments(raw)):
                yield (i,j),j,title,sentence
    idx = retr.Index(entries())
    assert len(idx.docs)==len(pids)
    assert all(idx.keys[row]==(i,j) for i,seq in enumerate(idx.docs) for j,row in enumerate(seq))
    return idx,pids


@dataclass(frozen=True)
class Answer:
    chosen: tuple
    whole: tuple
    pool: frozenset
    costs: tuple


def selection(index,F,pool,score):
    F = frozenset(map(int,F))
    pool = frozenset(map(int,pool))
    assert len(F)==10 and F<=pool
    ids = sorted({int(index.doc[i]) for i in pool})
    candidates = []
    for i in ids:
        seq = index.docs[i]
        relevant = [j+1 for j,v in enumerate(seq) if v in pool]
        old = [j+1 for j,v in enumerate(seq) if v in F]
        # No unavailable sentence is considered, even for incomplete paragraphs.
        value = round(max(float(score[v]) for v in seq if v in pool)*10**9)
        costs = [int(index.words[v]) for v in seq]
        candidates.append(dict(id=str(i),words=costs,candidate=relevant,selected=old,score=value))
    protected = preserve.repair({"paragraphs":candidates})
    assert protected["actual_cost_ceiling"] and not protected["added_outside_candidates"]
    assert not protected["supplement_allowed"] and protected["max_sentences"]==10
    cap = sum(int(index.words[x]) for x in F)
    assert cap==protected["max_words"]
    # Independent optimisation of the same complete-candidate bid list.
    complete = [c for c in candidates if len(c["candidate"])==len(c["words"])]
    bids = [(len(c["words"]),sum(c["words"]),c["score"]) for c in complete]
    indices,value,length,cost = preserve.sparse(bids,10,cap)
    assert value>=protected["utility"]
    def unpack(which):
        return frozenset(v for i in which for v in index.docs[int(i)])
    x = unpack(protected["chosen"])
    y = unpack(complete[j]["id"] for j in indices)
    chosen = (F,x,y)
    whole = tuple(frozenset(i for i in ids if set(index.docs[i])<=S) for S in chosen)
    costs = tuple(sum(int(index.words[i]) for i in S) for S in chosen)
    assert whole[0]<=whole[1] and whole[0]==set(map(int,protected["protected"]))
    assert all(S<=pool and len(S)<=10 and z<=cap for S,z in zip(chosen,costs))
    assert protected["selected_sentences"]==len(x) and protected["selected_words"]==costs[1]
    assert (length,cost)==(len(y),costs[2])
    assert x==unpack(whole[1]) and y==unpack(whole[2])
    return Answer(chosen,whole,pool,costs)


def predict(ctx,index):
    """Only available utterances, BM25 index and paragraphs. No evidence labels."""
    by_dialog = defaultdict(list)
    for key in ctx:
        by_dialog[key[0]].append(key[1])
    traces = sha256()
    records = {}
    for cid,turns in sorted(by_dialog.items()):
        b = np.zeros(index.n)
        h = np.zeros(index.n)
        recent = np.zeros(index.n)
        length = 0
        for t in sorted(turns):
            key = (cid,t)
            prefix = ctx[key]
            assert len(prefix)==2*t-1 and length==(2*t-3 if t>1 else 0)
            for j in range(length,len(prefix)):
                current = index.score(prefix[j])
                b *= .5
                b += current
                h += current
                if j%2:
                    recent = current
            length = len(prefix)
            if t==1:
                continue
            top = [retr.rank(v) for v in (current,b,recent,h)]
            anchors = {z for seq,k in zip(top,(5,10,5,3)) for z in seq[:k]}
            pool = {z for anchor in anchors for z in index.offset(anchor,range(-2,7))}
            F = index.expand(top[1][:10],(0,1,2))
            ans = selection(index,F,pool,b)
            records[key] = ans
            traces.update(json.dumps([key,sorted(ans.pool),[sorted(v) for v in ans.chosen],
                                      ans.costs],separators=(',',':')).encode()+b'\n')
        if len(records)//300>(len(records)-(len(turns)-1))//300:
            print("predicted",len(records),flush=True)
    assert len(records)==1193
    return records,traces.hexdigest()


def evaluate(train,pids,index,records):
    mapping = {pid:i for i,pid in enumerate(pids)}
    units = {}
    for key,r in records.items():
        cid,t = key
        targets = {frozenset(p["passage_id"] for p in y["evidence"])
                   for y in train[cid]["turns"][t-1]["labels"] if y["evidence"]}
        if not targets:
            continue
        g = [frozenset(mapping[p] for p in group) for group in targets if group<=mapping.keys()]
        target_rows = [frozenset(j for i in group for j in index.docs[i]) for group in g]
        affordable = [seq for seq in target_rows
                     if len(seq)<=10 and sum(int(index.words[j]) for j in seq)<=r.costs[0]]
        reachable = any(seq<=r.pool for seq in affordable)
        hit = tuple(int(any(seq<=x for seq in g)) for x in r.whole)
        assert hit==tuple(int(any(seq<=x for seq in target_rows)) for x in r.chosen)
        assert hit[0]<=hit[1] and max(hit)<=reachable
        units[key] = (hit,len(targets),[bool(g),bool(affordable),reachable])
    return units


def interval(keys,diff):
    ids,group = np.unique([cid for cid,t in keys],return_inverse=True)
    n = len(ids)
    size = np.bincount(group)
    sums = np.zeros((n,diff.shape[1]),dtype=np.int64)
    np.add.at(sums,group,diff)
    rng = np.random.Generator(np.random.PCG64(20261216))
    scores = []
    for i in range(0,10000,256):
        picks = rng.integers(0,n,(min(256,10000-i),n))
        scores.append(sums[picks].sum(axis=1)*100/size[picks].sum(axis=1)[:,None])
    return np.quantile(np.concatenate(scores),[.025,.975],axis=0).T.round(6).tolist()


def aggregate(units,records):
    keys = sorted(units)
    n = len(keys)
    assert n==1168 and len({i for i,j in keys})==249
    hit = np.asarray([units[k][0] for k in keys],dtype=np.int64)
    sentences = np.asarray([[len(s) for s in records[k].chosen] for k in keys])
    words = np.asarray([records[k].costs for k in keys])
    whole = np.asarray([[len(s) for s in records[k].whole] for k in keys])
    reach = np.asarray([units[k][2] for k in keys]).sum(axis=0)
    assert np.all(whole[:,1]>=whole[:,0])
    assert np.all(words[:,1:]<=words[:,0,None])
    assert np.all(sentences[:,1:]<=sentences[:,0,None])
    def breakdown(i):
        return dict(hits=int(hit[:,i].sum()),complete_paragraphs=int(whole[:,i].sum()),
            empty=int((sentences[:,i]==0).sum()),more_paragraphs=int((whole[:,i]>whole[:,0]).sum()),
            loses_protected_paragraphs=sum(not records[k].whole[0]<=records[k].whole[i] for k in keys),
            sentences=int(sentences[:,i].sum()),words=int(words[:,i].sum()),
            avg_sentences=round(float(sentences[:,i].mean()),6),
            avg_words=round(float(words[:,i].mean()),6))
    diff = np.column_stack([hit[:,i]-hit[:,j] for i,j in PAIRS])
    intervals = interval(keys,diff)
    tests = {}
    for m,(i,j) in enumerate(PAIRS):
        x = diff[:,m]
        tests[NAMES[i]+" minus "+NAMES[j]] = dict(win=int((x>0).sum()),loss=int((x<0).sum()),
            net=int(x.sum()),pp=round(float(100*x.mean()),6),ci_dialog=intervals[m],
            positive_dialogs=len({cid for (cid,t),v in zip(keys,x) if v>0}))
    return dict(n=n,dialogs=249,
            reachable=dict(zip(("catalog","catalog_and_budget","pool_and_budget"),map(int,reach))),
            alternatives={str(k):v for k,v in sorted(Counter(units[k][1] for k in keys).items())},
            methods={name:breakdown(i) for i,name in enumerate(NAMES)}, comparisons=tests)


def run():
    frozen = lock.require()
    ctx,catalog = data.visible()
    index,pids = make_index(catalog)
    del catalog
    print("catalogue",len(pids),index.n,flush=True)
    records,trace = predict(ctx,index)
    print("all predictions complete",len(records),trace,flush=True)
    train = data.read("train.json")
    # Restrict the labels to post-prediction scoring.
    units = evaluate(train,pids,index,records)
    summary = aggregate(units,records)
    return dict(lock_sha256=frozen,prelabel_predictions=len(records),prediction_sha256=trace,
                source_sha256={n:v[2] for n,v in data.URL.items()},
                original_paragraphs=len(pids),catalog_sentences=int(index.n),
                catalog_words=int(index.words.sum()),results=summary)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    p = argparse.ArgumentParser()
    p.add_argument("--record",action="store_true",help="initial recording only")
    args = p.parse_args()
    report = run()
    dest = HERE/"results.json"
    if args.record:
        with dest.open("xb") as f:
            f.write((json.dumps(report,indent=2)+"\n").encode())
    else:
        assert report==json.loads(dest.read_bytes())
    print("PASS",report["results"]["comparisons"],flush=True)
