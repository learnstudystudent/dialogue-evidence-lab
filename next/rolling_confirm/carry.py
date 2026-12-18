"""After inspecting the rolling results, test anchoring at the initial strict repair.

This is a post hoc sensitivity check. It never changes the sealed replay.
"""
from __future__ import annotations
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from audit import check
import replay as r


def carried(index,lookup,prefix,old,union):
    score = np.zeros(index.n)
    for text in prefix:
        score *= .5
        score += index.score(text)
    cap = old.costs[0]
    locked = old.whole[1]
    assert old.whole[0]<=locked
    available = sorted({p for p,j in union.pool},key=lookup.get)
    offers = []
    bids,fees = [],{}
    for p in available:
        ids = index.docs[lookup[p]]
        if not all((p,j) in union.pool for j in range(len(ids))):
            continue
        score_p = round(max(float(score[i]) for i in ids)*1e9)
        costs = [int(index.words[i]) for i in ids]
        positions = list(range(1,len(ids)+1))
        offers.append(dict(id=p,words=costs,candidate=positions,
                       selected=positions if p in locked else [],score=score_p))
        if p not in locked:
            fees[lookup[p]] = (len(ids),sum(costs))
            bids.append((lookup[p],score_p))
    selected = r.base.preserve.repair(
        dict(paragraphs=offers,max_sentences=10,max_words=cap),limits=True)
    chosen = set(selected["chosen"])
    assert locked==set(selected["protected"]) and locked<=chosen
    assert selected["previous_sentences"]==len(old.chosen[1])
    assert selected["previous_words"]==old.costs[1]
    assert selected["selected_words"]<=cap and selected["selected_sentences"]<=10
    assert selected["added_outside_candidates"]==0
    room,budget = 10-len(old.chosen[1]),cap-old.costs[1]
    verify = check.plan(bids,fees,room,budget)
    assert set(verify)=={lookup[p] for p in chosen-locked}
    feasible = any(n<=room and w<=budget for n,w in fees.values())
    return frozenset(chosen),feasible


def all_choices(main):
    ctx,exposed,ids = r.visible()
    source,price = {},{}
    answers = {m:{} for m in r.MODES}
    extra,new = {},{}
    for t in range(1,8):
        current = {k:v for k,v in ctx.items() if k[1]==t}
        batch,_ = r.data.source.library(exposed[t],current)
        for p,x in batch.items():
            assert source.setdefault(p,x)==x
        index,pids = r.base.make_index(source)
        lookup = {p:i for i,p in enumerate(pids)}
        for p,i in lookup.items():
            price[p] = tuple(int(index.words[x]) for x in index.docs[i])
        if t==1:
            records,digest = r.base.predict(ctx,index)
            assert digest==r.ORIGINAL["prediction_sha256"]
            answers["fixed"] = {k:r.canonical(a,index,pids) for k,a in records.items()}
        else:
            for key,prefix in current.items():
                old = answers["fixed"][key]
                more,extra[key] = r.new_predictions(index,pids,lookup,prefix,old)
                for m,row in zip(r.MODES[1:],more):
                    answers[m][key] = row
                new[key] = carried(index,lookup,prefix,old,more[2])
        print("carry round",t,flush=True)
        del index,lookup,pids
    assert r.fingerprint(answers,extra)==main["prediction_sha256"]
    return answers,extra,new,price


def compare(old,union,extra,carry,price):
    train = r.data.read("train.json")
    rows,hits,slack = {},Counter(),Counter()
    tag = sha256()
    for key in sorted(carry):
        chosen,feasible = carry[key]
        tag.update(json.dumps([key,sorted(chosen)],ensure_ascii=False,separators=(",",":")).encode("utf8")+b"\n")
        a,b = old[key],union[key]
        expanded = r.rows(chosen,price)
        assert a.chosen[1]<=expanded<=b.pool
        assert len(expanded)<=10 and r.cost(expanded,price)<=a.costs[0]
        cid,t = key
        labels = train[cid]["turns"][t-1]["labels"]
        refs = [frozenset(p["passage_id"] for p in y["evidence"]) for y in labels if y["evidence"]]
        if not refs:
            continue
        direct = {p for p,j in extra[key]}
        assert extra[key]==r.rows(direct,price)
        def hit(x):
            return int(any(g<=x for g in refs))
        cases = dict(originalF=hit(a.whole[0]),fixed=hit(a.whole[1]),union=hit(b.whole[1]),
                     carry=hit(chosen),direct0=hit(direct))
        assert cases["originalF"]<=cases["fixed"]<=cases["carry"]
        ceiling = any(len(s)<=10 and r.cost(s,price)<=a.costs[0]
                      for g in refs if g<={p for p,j in b.pool}
                      for s in [r.rows(g|a.whole[1],price)] if s<=b.pool)
        assert cases["carry"]<=ceiling
        rows[key] = cases
        hits.update(cases)
        slack.update(dict(before_sentences=10-len(a.chosen[1]),before_words=a.costs[0]-a.costs[1],
                         before_sentence_full=int(len(a.chosen[1])==10),
                         before_word_full=int(a.costs[0]==a.costs[1]),
                         before_room_both=int(len(a.chosen[1])<10 and a.costs[1]<a.costs[0]),
                         after_sentences=10-len(expanded),after_words=a.costs[0]-r.cost(expanded,price),
                         can_add=int(feasible),did_add=int(chosen!=a.whole[1]),
                         added_paragraphs=len(chosen-a.whole[1]),empty=int(not chosen),
                         ceiling=int(ceiling),
                         direct0_drops_F_paragraph=int(not a.whole[0]<=direct),
                         direct0_drops_fixed_paragraph=int(not a.whole[1]<=direct)))
    assert len(rows)==1168
    pairs = [("carry","fixed"),("carry","union"),("direct0","union"),("direct0","originalF")]
    keys = sorted(rows)
    diffs = np.asarray([[rows[k][a]-rows[k][b] for a,b in pairs] for k in keys])
    ci = r.base.interval(keys,diffs)
    paired = {}
    for i,(a,b) in enumerate(pairs):
        d = diffs[:,i]
        paired[f"{a} minus {b}"] = dict(win=int((d>0).sum()),loss=int((d<0).sum()),
            net=int(d.sum()),pp=round(float(d.mean()*100),6),ci_dialog=ci[i])
    return dict(predictions=len(carry),prediction_sha256=tag.hexdigest(),n=len(rows),
                hits=hits,paired=paired,slack=slack)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    main = json.loads((HERE/"results.json").read_bytes())
    assert main["seal"]==r.seal.require()
    answers,extra,new,price = all_choices(main)
    result = compare(answers["fixed"],answers["union"],extra,new,price)
    result["sources"] = {n:r.seal.digest(HERE/n) for n in ("carry.py","CARRY.md","results.json")}
    dest = HERE/"carry.json"
    if args.record:
        with dest.open("xb") as f:
            f.write((json.dumps(result,indent=2)+"\n").encode())
    else:
        assert result==json.loads(dest.read_bytes())
    print("PASS",result["hits"],result["slack"])
