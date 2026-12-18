"""Second reconstruction of the turn clock, selections, costs and paired outcomes.

Uses only the independent checker from confirm and Python/NumPy, without the
primary retriever, optimizer, splitter, replay or label evaluator.
"""
from __future__ import annotations
from collections import Counter,defaultdict
import argparse
import ast
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
CONF = HERE.parent/"confirm"
spec = importlib.util.spec_from_file_location("audit_baseline",CONF/"audit.py")
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)
MODES = ["fixed","rolling","rerank","union"]


def export(c,solutions,pool,fees):
    def positions(s):
        return sorted((c.ids[c.owner[x]],x-c.docs[c.owner[x]].start) for x in s)
    return [positions(pool),[positions(v) for v in solutions],list(fees)]


def align(c,values):
    return {c.docs[c.pid_to_num[pid]][j] for pid,j in values}


def bridge(c,hist,pool,original,cap):
    docs = c.docs
    complete = {d for d in {c.owner[x] for x in pool} if set(docs[d])<=pool}
    fixed = {d for d in complete if set(docs[d])<=original}
    bid = {d:round(1e9*max(hist[j] for j in docs[d])) for d in complete}
    fees = {d:(len(docs[d]),sum(c.cost[j] for j in docs[d])) for d in complete}
    def optimize(must):
        k = 10-sum(fees[d][0] for d in must)
        b = cap-sum(fees[d][1] for d in must)
        assert min(k,b)>=0
        chosen = check.plan([(d,bid[d]) for d in complete-must],fees,k,b)
        return {i for d in must.union(chosen) for i in docs[d]}
    y = optimize(set())
    if not original:
        return export(c,[y],pool,[sum(c.cost[j] for j in y)])[1][0]
    assert original<=pool
    assert cap==sum(c.cost[j] for j in original)
    sol = [original,optimize(fixed),y]
    return export(c,sol,pool,[sum(c.cost[j] for j in s) for s in sol])


def reconstruct(report):
    train,table = [check.read_verified(name,report["inputs"][name])
                   for name in ("train.json","bm25_train.json")]
    catalogue,solutions,sizes,words,first = {},{},{},{},{}
    clock = {}
    for t in range(1,8):
        seen = set()
        for x in table:
            if int(x["turn_id"])!=t:
                continue
            uid = x["conv_id"]
            assert uid not in seen
            seen.add(uid)
            prefix = train[uid]["turns"][t-1]["context"]
            assert x["question"].split(" [SEP] ")==prefix
            for item in x["ctxs"]:
                p = item["id"]
                pair = item["title"].replace(" [SEP] "," "),ast.literal_eval(item["text"])
                assert catalogue.setdefault(p,pair)==pair
                first.setdefault(p,t)
        c = check.Corpus(catalogue)
        clock[str(t)] = dict(queries=len(seen),distinct_paragraphs=len(c.ids),sentences=c.N)
        assert clock[str(t)]==report["libraries"][str(t)]
        for i,p in enumerate(c.ids):
            sizes[p] = len(c.docs[i])
            words[p] = sum(c.cost[j] for j in c.docs[i])
        if t==1:
            fixed,tag = check.replay(c,train)
            assert tag==json.loads((CONF/"results.json").read_bytes())["prediction_sha256"]
            solutions = {k:[export(c,*v)] for k,v in fixed.items()}
        else:
            for uid in sorted(seen):
                seq = train[uid]["turns"][t-1]["context"]
                hist = np.zeros(c.N)
                flat = np.zeros(c.N)
                for j,text in enumerate(seq):
                    instant = c.score(text)
                    hist = hist*.5+instant
                    flat += instant
                    if j%2:
                        prev = instant
                order,pool,fees = check.select(c,hist,instant,prev,flat)
                step = solutions[uid,t]
                p0,f0,c0 = step[0]
                old = align(c,f0[0])
                initial = align(c,p0)
                step.append(export(c,order,pool,fees))
                step.append(bridge(c,hist,initial,old,c0[0]))
                step.append(bridge(c,hist,initial|pool,old,c0[0]))
                step.append(bridge(c,hist,pool,set(),c0[0]))
        print("audit round",t,c.N,flush=True)
        del c
    digest = sha256()
    for key in sorted(solutions):
        line = json.dumps([key]+solutions[key],ensure_ascii=False,separators=(",",":"))
        digest.update((line+"\n").encode("utf8"))
    assert digest.hexdigest()==report["prediction_sha256"]
    return train,solutions,sizes,words,first


def evaluate(train,solutions,sizes,words,first,report):
    summary = report["summary"]
    grouped,seen,values = defaultdict(list),Counter(),{}
    bounds = {m:defaultdict(Counter) for m in (*MODES,"rolling0")}
    outside = {m:defaultdict(Counter) for m in (*MODES,"rolling0")}
    for (cid,t),row in sorted(solutions.items()):
        labels = train[cid]["turns"][t-1]["labels"]
        alternatives = [set(e["passage_id"] for e in l["evidence"]) for l in labels if l["evidence"]]
        if not alternatives:
            continue
        def whole(collection):
            counts = Counter(p for p,j in collection)
            assert len(set(collection))==len(collection)
            return {p for p,n in counts.items() if n==sizes[p]}
        outcomes = {}
        orig = [g for g in alternatives if max(first.get(p,99) for p in g)==1]
        for i,name in enumerate((*MODES,"rolling0")):
            pool,chosen,fees = row[i if i<4 else 1]
            cap = fees[0] if i<4 else row[0][2][0]
            groups = [g for g in alternatives if max(first.get(p,99) for p in g)<=(1 if i in (0,2) else t)]
            covered = whole(pool)
            possible = [g for g in groups if g<=covered]
            protected = [g|whole(chosen[0]) for g in possible]
            for k,sets in zip(("catalog","pool","protected"),(groups,possible,protected)):
                amounts = [(sum(sizes[p] for p in g),sum(words[p] for p in g)) for g in sets]
                facts = dict(any=int(bool(sets)),sentences=int(any(n<=10 for n,w in amounts)),
                    words=int(any(w<=cap for n,w in amounts)),both=int(any(n<=10 and w<=cap for n,w in amounts)))
                bounds[name][k].update(facts)
                if not orig:
                    outside[name][k].update(facts)
            if i<4:
                for j,method in enumerate(check.BASE):
                    outcomes[name+"."+method] = int(any(g<=whole(chosen[j]) for g in alternatives))
        outcomes["direct0"] = int(any(g<=whole(row[-1]) for g in alternatives))
        grouped[cid].append(outcomes)
        seen.update(outcomes)
        values[cid,t] = outcomes
    assert len(values)==1168 and len(grouped)==249
    assert bounds==summary["ceilings"]["all"] and outside==summary["ceilings"]["previously_outside"]
    for m in MODES:
        for k in check.BASE:
            assert seen[m+"."+k]==summary["configurations"][m]["methods"][k]["hits"]
    assert seen["direct0"]==summary["direct0"]["hits"]
    comparisons = {tuple(name.split(" minus ")):r for name,r in summary["paired"].items()}
    for m in MODES:
        for name,r in summary["configurations"][m]["comparisons"].items():
            comparisons[tuple(m+"."+k for k in name.split(" minus "))] = r
    rng = np.random.default_rng(20261216)
    draws = rng.integers(0,len(grouped),(10000,len(grouped)))
    total = np.array(list(map(len,grouped.values())))[draws].sum(axis=1)
    for (a,b),r in comparisons.items():
        z = np.array([v[a]-v[b] for v in values.values()])
        assert int(sum(z>0))==r["win"] and int(sum(z<0))==r["loss"]
        assert int(z.sum())==r["net"] and round(float(100*z.sum()/len(values)),6)==r["pp"]
        cluster = np.array([sum(v[a]-v[b] for v in group) for group in grouped.values()])
        diff = cluster[draws].sum(axis=1)*100/total
        assert np.percentile(diff,[2.5,97.5]).round(6).tolist()==r["ci_dialog"]
    return dict(results_sha256=sha256((HERE/"results.json").read_bytes().replace(b"\r\n",b"\n")).hexdigest(),
                prediction_sha256=report["prediction_sha256"],predictions=len(solutions),
                method_selections=13*len(solutions),comparisons=len(comparisons),turns=len(values),
                dialogues=len(grouped),bounded_cells=2*5*3*4)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for audit")
    parser = argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    report = json.loads((HERE/"results.json").read_bytes())
    result = evaluate(*reconstruct(report),report)
    path = HERE/"audit.json"
    if args.record:
        with path.open("xb") as f:
            f.write((json.dumps(result,indent=2)+"\n").encode())
    else:
        assert json.loads(path.read_bytes())==result
    print("PASS",result)
