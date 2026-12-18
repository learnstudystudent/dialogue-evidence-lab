"""Post-hoc InSCIt replay with a synchronized turn clock and explicit cost bridges."""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from math import isfinite
from pathlib import Path
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import seal
sys.path.insert(0,str(HERE.parent/"confirm"))
import experiment as base

data = base.data
MODES = ("fixed","rolling","rerank","union")
ORIGINAL = json.loads((HERE.parent/"confirm/results.json").read_bytes())


def visible():
    # Check historical responses once. No current labels leave this function.
    dialogs = data.read("train.json")
    ctx = data.source.contexts(dialogs)
    nprev = 0
    for thread in dialogs.values():
        for before,after in zip(thread["turns"],thread["turns"][1:]):
            assert after["context"][-2] in {y["response"] for y in before["labels"]}
            nprev += 1
    del dialogs
    assert len(ctx)==1443 and nprev==1193
    rows = data.read("bm25_train.json")
    exposed = defaultdict(list)
    ids = {}
    for row in rows:
        key = row["conv_id"],int(row["turn_id"])
        assert key not in ids
        assert row["question"]==" [SEP] ".join(ctx[key])
        ps = row["ctxs"]
        ids[key] = frozenset(p["id"] for p in ps)
        assert len(ids[key])==len(ps)==100
        published = [p["score"] for p in ps]
        assert all(isfinite(v) and v>0 for v in published)
        assert published==sorted(published,reverse=True)
        clean = [dict(id=p["id"],title=p["title"],text=p["text"]) for p in ps]
        exposed[key[1]].append(dict(conv_id=key[0],turn_id=key[1],question=row["question"],ctxs=clean))
    assert set(ctx)==set(ids)
    return ctx,exposed,ids


def canonical(ans,index,pids):
    def convert(s):
        return frozenset((pids[i],j) for r in s for i,j in [index.keys[r]])
    return base.Answer(tuple(map(convert,ans.chosen)),
        tuple(frozenset(pids[i] for i in group) for group in ans.whole),
        convert(ans.pool),tuple(map(int,ans.costs)))


def direct_fixed(index,pool,h,cap):
    ids = sorted({int(index.doc[i]) for i in pool})
    ok = [i for i in ids if set(index.docs[i])<=pool]
    offers = [(len(index.docs[i]),sum(int(index.words[j]) for j in index.docs[i]),
               round(max(float(h[j]) for j in index.docs[i])*1e9)) for i in ok]
    chosen,_,n,w = base.preserve.sparse(offers,10,cap)
    selected = frozenset(v for j in chosen for v in index.docs[ok[j]])
    assert len(selected)==n<=10 and w<=cap and selected<=pool
    assert w==sum(int(index.words[i]) for i in selected)
    return selected


def new_predictions(index,pids,lookup,prefix,old):
    # Prefix is rescored on exactly this turn's index, including historical utterances.
    h = np.zeros(index.n)
    flat = np.zeros(index.n)
    for i,text in enumerate(prefix):
        current = index.score(text)
        h *= .5
        h += current
        flat += current
        if i%2:
            prev = current
    ranked = [base.retr.rank(x) for x in (current,h,prev,flat)]
    centers = {v for order,k in zip(ranked,(5,10,5,3)) for v in order[:k]}
    pool = {v for c in centers for v in index.offset(c,range(-2,7))}
    f = index.expand(ranked[1][:10],(0,1,2))
    def translate(s):
        return {index.ids[lookup[p],j] for p,j in s}
    f0,p0 = translate(old.chosen[0]),translate(old.pool)
    current = base.selection(index,f,pool,h)
    rerank = base.selection(index,f0,p0,h)
    combined = base.selection(index,f0,p0|pool,h)
    direct0 = direct_fixed(index,pool,h,old.costs[0])
    assert current.chosen[2]==direct_fixed(index,pool,h,current.costs[0])
    mapped = {(pids[i],j) for r in direct0 for i,j in [index.keys[r]]}
    return tuple(canonical(a,index,pids) for a in (current,rerank,combined)),frozenset(mapped)


def fingerprint(records,extra):
    h = sha256()
    for key in sorted(records["fixed"]):
        row = [key]
        for mode in MODES:
            a = records[mode][key]
            row.append([sorted(a.pool),[sorted(s) for s in a.chosen],a.costs])
        row.append(sorted(extra[key]))
        h.update(json.dumps(row,ensure_ascii=False,separators=(",",":")).encode("utf8")+b"\n")
    return h.hexdigest()


def predict(ctx,exposed):
    reports,library,when,price = {},{},{},{}
    records = {m:{} for m in MODES}
    extra = {}
    for t in range(1,8):
        current = {k:v for k,v in ctx.items() if k[1]==t}
        batch,_ = data.source.library(exposed[t],current)
        for pid,p in batch.items():
            assert library.setdefault(pid,p)==p
            when.setdefault(pid,t)
        idx,pids = base.make_index(library)
        ids = {p:i for i,p in enumerate(pids)}
        for p,i in ids.items():
            row = tuple(int(idx.words[j]) for j in idx.docs[i])
            assert price.setdefault(p,row)==row and when[p]<=t
        reports[str(t)] = dict(queries=len(current),distinct_paragraphs=len(pids),sentences=int(idx.n))
        if t==1:
            original,trace = base.predict(ctx,idx)
            assert trace==ORIGINAL["prediction_sha256"]
            records["fixed"] = {k:canonical(v,idx,pids) for k,v in original.items()}
            del original
        else:
            for key,prefix in current.items():
                subset,extra[key] = new_predictions(idx,pids,ids,prefix,records["fixed"][key])
                for mode,row in zip(MODES[1:],subset):
                    records[mode][key] = row
        print("turn",t,reports[str(t)],flush=True)
        del idx,pids,ids
    assert len(when)==62532 and len(extra)==1193
    assert all(set(group)==set(extra) for group in records.values())
    return records,extra,reports,when,price,library


def rows(group,price):
    return frozenset((p,j) for p in group for j in range(len(price[p])))


def cost(seq,price):
    return sum(price[p][j] for p,j in seq)


def fits(sets,maximum,price):
    options = [(len(z)<=10,cost(z,price)<=maximum) for z in sets]
    return dict(any=bool(options),sentences=any(a for a,b in options),
                words=any(b for a,b in options),both=any(a and b for a,b in options))


def score(a,targets,eligible,price,cap):
    allsets = [rows(g,price) for g in eligible]
    available = [z for z in allsets if z<=a.pool]
    fixed = rows(a.whole[0],price)
    levels = dict(catalog=fits(allsets,cap,price),pool=fits(available,cap,price),
                  protected=fits([fixed|z for z in available],cap,price))
    hits = tuple(int(any(g<=s for g in targets)) for s in a.whole)
    assert hits==tuple(int(any(g<=s for g in allsets)) for s in a.chosen)
    assert hits[0]<=hits[1]
    return levels,hits


def stage(levels,hit):
    if not levels["catalog"]["any"]:
        return "outside"
    if not levels["catalog"]["sentences"]:
        return "too_many_sentences"
    if not levels["catalog"]["both"]:
        return "words_after_sentence_limit"
    if not levels["pool"]["both"]:
        return "pool_miss"
    if not levels["protected"]["both"]:
        return "lock_miss"
    if not hit:
        return "selection_miss"
    return "hit"


def pairwise(found):
    names = ("fixed","rerank","union","rolling")
    pairs = []
    for m in ("keep.strict","direct","F"):
        for a,b in (("union","fixed"),("rerank","fixed"),("union","rerank"),("rolling","fixed")):
            if m=="F" and a!="rolling":
                continue
            pairs.append((a+"."+m,b+"."+m))
    pairs += [("rolling.direct","direct0"),("direct0","fixed.direct"),("union.direct","direct0")]
    keys = sorted(found)
    out = {}
    diffs = np.array([[found[k][x]-found[k][y] for x,y in pairs] for k in keys])
    ci = base.interval(keys,diffs)
    for j,(x,y) in enumerate(pairs):
        z = diffs[:,j]
        out[x+" minus "+y] = dict(win=int((z>0).sum()),loss=int((z<0).sum()),
            net=int(z.sum()),pp=round(float(z.mean()*100),6),ci_dialog=ci[j])
    return out


def evaluate(records,extra,when,price,library,ids):
    train = data.read("train.json")
    metrics = {m:{} for m in MODES}
    found = {}
    bands = ["all","previously_outside"]
    feasible = {b:{m:{k:Counter() for k in ("catalog","pool","protected")}
                   for m in (*MODES,"rolling0")} for b in bands}
    losses = {b:{m:Counter() for m in MODES} for b in bands}
    arrival,origin,stats,capchange = Counter(),Counter(),Counter(),Counter()
    by_origin = defaultdict(Counter)
    reach_change = defaultdict(Counter)
    for key in sorted(extra):
        cid,t = key
        old = records["fixed"][key]
        active = records["rolling"][key]
        combined = records["union"][key]
        changed = records["rerank"][key]
        assert old.chosen[0]==combined.chosen[0]==changed.chosen[0]
        assert old.pool==changed.pool and old.pool|active.pool==combined.pool
        assert all(when[p]<=1 for p,j in old.pool)
        assert all(when[p]<=t for p,j in active.pool)
        assert len(extra[key])<=10 and cost(extra[key],price)<=old.costs[0]
        assert extra[key]<=active.pool and rows({p for p,j in extra[key]},price)==extra[key]
        for m in MODES:
            a = records[m][key]
            assert a.whole[0]<=a.whole[1] and len(a.chosen[0])==10
            for i,s in enumerate(a.chosen):
                assert s<=a.pool and len(s)<=10 and cost(s,price)==a.costs[i]<=a.costs[0]
                assert a.whole[i]=={p for p,j in s if rows((p,),price)<=s}
                if i:
                    assert s==rows(a.whole[i],price)

        refs = train[cid]["turns"][t-1]["labels"]
        targets = {frozenset(p["passage_id"] for p in y["evidence"]) for y in refs if y["evidence"]}
        if not targets:
            continue
        for y in refs:
            for p in y["evidence"]:
                if p["passage_id"] in library:
                    assert library[p["passage_id"]][1]==p["passage_text"]
        original = [g for g in targets if all(when.get(p,99)==1 for p in g)]
        prior = [g for g in targets if all(when.get(p,99)<t for p in g)]
        this = [g for g in targets if all(when.get(p,99)<=t for p in g)]
        this_only = [g for g in this if all(when[p]<t or p in ids[key] for p in g)]
        own = set().union(*(ids[cid,i] for i in range(2,t+1)))
        solo = [g for g in this if all(when[p]==1 or p in own for p in g)]
        category = ("fixed" if original else "before_t" if prior else
                    "current_user" if this_only else "concurrent_others" if this else "unavailable")
        arrival[category] += 1
        origin["fixed_plus_own"] += int(bool(solo))
        origin["only_previous_rounds"] += int(bool(prior))
        origin["previous_plus_current_user"] += int(bool(this_only))
        origin["all_synchronized"] += int(bool(this))
        group = bands[:1] if original else bands
        per = {}
        found[key] = {}
        for m in MODES:
            a = records[m][key]
            scope = original if m in ("fixed","rerank") else this
            lv,hits = score(a,targets,scope,price,a.costs[0])
            assert hits[1]<=lv["protected"]["both"] and hits[2]<=lv["pool"]["both"]
            per[m] = lv
            metrics[m][key] = hits,len(targets),[lv["catalog"]["any"],lv["catalog"]["both"],lv["pool"]["both"]]
            for name,val in zip(base.NAMES,hits):
                found[key][m+"."+name] = val
            for b in group:
                losses[b][m][stage(lv,hits[1])] += 1
        fixed_cap = old.costs[0]
        lv,_ = score(active,targets,this,price,fixed_cap)
        per["rolling0"] = lv
        assert per["union"]["catalog"]==lv["catalog"]
        assert per["fixed"]==per["rerank"]
        for k in ("catalog","pool","protected"):
            for b in group:
                for m,q in per.items():
                    feasible[b][m][k].update(q[k])
            for rule in ("any","sentences","words","both"):
                assert per["fixed"][k][rule]<=per["union"][k][rule]
        for first,last,k in (("fixed","rolling0","catalog"),("fixed","rolling0","pool"),
                            ("fixed","union","pool"),("rolling0","union","pool"),
                            ("rolling0","rolling","pool"),("rolling0","rolling","catalog"),
                            ("fixed","union","protected")):
            z = int(per[last][k]["both"])-int(per[first][k]["both"])
            reach_change[f"{last} minus {first} within {k}"]["win" if z>0 else "loss" if z<0 else "tie"] += 1
        direct_hit = int(any(rows(g,price)<=extra[key] for g in this))
        assert direct_hit<=lv["pool"]["both"]
        found[key]["direct0"] = direct_hit
        stats.update(dict(hits=direct_hit,words=cost(extra[key],price),sentences=len(extra[key]),
                          empty=int(not extra[key])))
        by_origin[category].update(found[key])
        delta = active.costs[0]-fixed_cap
        capchange["larger" if delta>0 else "smaller" if delta<0 else "equal"] += 1
        capchange["absolute_word_difference"] += abs(delta)

    result = {m:base.aggregate(metrics[m],records[m]) for m in MODES}
    assert result["fixed"]==ORIGINAL["results"]
    assert sum(arrival.values())==1168 and arrival["fixed"]==273
    for b,n in zip(bands,(1168,895)):
        for m in MODES:
            assert sum(losses[b][m].values())==n
    assert stats["hits"]==sum(v["direct0"] for v in found.values())
    return dict(configurations=result,direct0=stats,paired=pairwise(found),
        first_available=arrival,catalog_scope=origin,hits_by_origin=dict(by_origin),
        original_F_vs_rolling_F=capchange,ceilings=feasible,waterfall=losses,
        feasible_paired=dict(reach_change))


def run():
    stamp = seal.require()
    base.lock.require()
    ctx,exposed,ids = visible()
    records,extra,scope,when,price,library = predict(ctx,exposed)
    tag = fingerprint(records,extra)
    print("pre-label trace",tag,flush=True)
    return dict(seal=stamp,inputs=ORIGINAL["source_sha256"],prediction_sha256=tag,
        before_scoring=len(extra),upstream_queries=len(ctx),libraries=scope,
        summary=evaluate(records,extra,when,price,library,ids))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for replay")
    parser = argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    report = run()
    target = HERE/"results.json"
    if args.record:
        with target.open("xb") as f:
            f.write((json.dumps(report,indent=2)+"\n").encode())
    else:
        assert json.loads(target.read_bytes())==report
    print("PASS",report["summary"]["paired"]["union.keep.strict minus fixed.keep.strict"])
