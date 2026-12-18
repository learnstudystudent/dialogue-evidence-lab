"""Read-only QA audit after publication of the frozen risk experiment."""
from __future__ import annotations
from collections import Counter,defaultdict
from fractions import Fraction as Q
from pathlib import Path
import json
import os
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
RISK = ROOT/"reader_risk"
CACHE = RISK/".cache"
sys.dont_write_bytecode = True
sys.path.insert(0,str(ROOT/"reader_audit"))
for key in ("OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[key]="2"
os.environ.update(HF_HUB_OFFLINE="1",TRANSFORMERS_OFFLINE="1",TOKENIZERS_PARALLELISM="false")
import independent as io
import verify as ref
from span_counts import check_context
import numpy as np

MODELS = ("joint","minimax","private")
FIELDS = ("F1","EM","hit_pp","words")


def completed():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    if not (RISK/"results.json").is_file():
        raise RuntimeError("Wait for both frozen experiments to finish")
    report = json.loads((RISK/"results.json").read_bytes())
    parent = io.completed()
    assert set(report["results"])==set(report["metadata"])==set(io.TAGS)
    seal = RISK/"lock.json"
    for source,expected in json.loads(seal.read_bytes()).items():
        assert io.digest(ROOT/source,True)==expected
    for name,file in (("audit","audit.json"),("spans","spans.json")):
        h = json.loads((ROOT/"reader_audit"/file).read_bytes())
        for s,v in h["scripts" if name=="audit" else "sources"].items():
            assert io.digest(ROOT/"reader_audit"/s,True)==v
    assert report["metadata"]==json.loads((CACHE/"reading.json").read_bytes())
    for tag,item in report["metadata"].items():
        assert item["lock"]==io.digest(seal,True)
        assert item["action_hash"]==io.digest(CACHE/f"{tag}.actions.jsonl")
        assert item["answer_hash"]==io.digest(CACHE/f"{tag}.answers.jsonl")
        assert item["count"]==parent["selection"][tag]["nonfirst"]
        ledger = json.loads((CACHE/f"{tag}.picks.json").read_bytes())
        assert ledger=={k:item[k] for k in ledger}
    return report,parent


def probability(rows):
    assert type(rows) is list and rows
    normalized = []
    for p,m in rows:
        assert type(p) is str and str(Q(p))==p and 0<Q(p)<=1
        normalized.append(Q(p))
    assert sum(normalized)==1
    assert len(set(tuple(m) for p,m in rows))==len(rows)
    return normalized


def action(index,original,fees,entry):
    (base,fixed,mix),info,opp,rival = entry
    assert base==original[1]
    total,raw,pure,val,n = info
    assert all(type(x) is int and x>=0 for x in (total,raw,pure,n))
    assert type(val) is str and str(Q(val))==val
    value = Q(val)
    assert 0<=value<=pure<=raw<=total and pure<=2*value
    probs = probability(mix)
    if total:
        probability(opp)
        assert max(len(opp),len(mix))<=max(1,n)
    else:
        assert base==fixed and mix==[["1",base]] and not opp and not rival and not n
    selections = [base,fixed]+[m for p,m in mix]
    for mask in selections+[rival]+[u for p,u in opp]:
        index.parts(mask)
        assert sum(index.cost[i] for i in mask)<=fees[-1]
    return selections,probs,(total,raw,pure,value,len(probs),n)


def checked(tag,book,tok,manifest):
    tally,window = Counter(),Counter()
    items = []
    maximum = steps = 0
    with (CACHE/f"{tag}.actions.jsonl").open("rb") as choices,(CACHE/f"{tag}.answers.jsonl").open("rb") as answers:
        for old,u,v in zip(io.lines(tag,book),choices,answers,strict=True):
            d,t,masks,stored,fees = old
            i,j,*entry = json.loads(u)
            k,l,pred = json.loads(v)
            assert (i,j)==(k,l)==(d,t)
            assert all(type(q) is int for q in (i,j,k,l))
            chosen,weights,info = action(book,masks,fees,entry)
            maximum = max(maximum,len(weights))
            steps = max(steps,info[-1])
            assert len(pred)==len(chosen)
            question = book.items[d][3][t]
            lookup = {}
            for mask,ans in zip(masks,stored,strict=True):
                assert lookup.setdefault(tuple(mask),ans)==ans
            initial = set(lookup)
            guesses = []
            for mask,ans in zip(chosen,pred,strict=True):
                key = tuple(mask)
                fragments = book.parts(mask)
                subwords = [tok.offsets(p) for p in fragments]
                text = ref.verify_position(fragments,subwords,len(tok.offsets(question)),ans)
                if key in lookup:
                    assert lookup[key]==ans
                    tally["reused_reader" if key in initial else "reused_same_question"] += 1
                else:
                    lookup[key] = ans
                    tally["new"] += 1
                    window.update(check_context(question,fragments,tok))
                guesses.append(text)
                tally["choices"] += 1
                tally["empty"] += int(not text)
            tally["nonfirst"] += 1
            tally["zero_mass"] += int(not info[0])
            items.append((d,t,chosen,weights,info,guesses))
    assert maximum==manifest["largest_support"] and steps==manifest["most_rounds"]
    assert tally["choices"]==manifest["all_choices"] and tally["nonfirst"]==manifest["count"]
    assert tally["new"]==manifest["new_contexts"]==window["contexts"]
    assert tally["new"]+tally["reused_reader"]+tally["reused_same_question"]==tally["choices"]
    for key in ("windows","legal_spans"):
        assert window[key]==manifest["new_span_checks"].get(key,0)
    assert 0<=manifest["new_span_checks"].get("ties",0)<=window["windows"]
    return items,dict(actions=dict(tally),unseen=dict(window),largest_support=maximum,most_rounds=steps)


def outcomes(guess,refs,selected,targets,cost):
    proposed = ref.normal(guess)
    answer = proposed.split()
    valid = set(map(ref.normal,refs))
    assert valid and "" not in valid
    best = Q(0)
    for raw in valid:
        words = raw.split()
        common = sum(min(words.count(w),answer.count(w)) for w in set(words)&set(answer))
        best = max(best,Q(common*2,len(answer)+len(words)))
    return best,Q(int(proposed in valid)),Q(int(any(g.issubset(selected) for g in targets))),Q(sum(cost[i] for i in selected))


def weighted(weights,values):
    assert len(weights)==len(values)
    return tuple(sum((w*point[j] for w,point in zip(weights,values,strict=True)),Q(0)) for j in range(4))


def score(tag,book,items):
    facts = Counter()
    rows = []
    for d,t,chosen,p,info,answers in items:
        targets,refs = ref.labels(tag,book,d,t,facts)
        if not targets:
            continue
        points = [outcomes(a,refs,u,targets,book.cost) for u,a in zip(chosen,answers,strict=True)]
        expected = weighted(p,points[2:])
        assert all(0<=z<=1 for z in expected[:3])
        rows.append((d,[points[0],points[1],expected],info))
    if tag=="coqa":
        assert facts["equivalent_additional_answers"]==3*len(rows)
    return rows


def paired(rows):
    clusters = defaultdict(list)
    for d,values,info in rows:
        clusters[d].append([float(values[2][j]-values[i][j]) for i in (0,1) for j in range(4)])
    n = len(rows)
    k = len(clusters)
    table = np.array([[len(v),*map(sum,zip(*v))] for d,v in sorted(clusters.items())])
    points = np.array([z for d,v in sorted(clusters.items()) for z in v])
    assert len(points)==n
    rng = np.random.default_rng(20261216)
    runs = []
    for _ in range(50):
        draws = rng.integers(0,k,(200,k))
        freq = np.bincount((draws+k*np.arange(200)[:,None]).ravel(),minlength=200*k).reshape(200,k)
        estimate = np.einsum("ij,jk->ik",freq,table)
        runs.append(estimate[:,1:]/estimate[:,0:1])
    bounds = np.quantile(np.vstack(runs),[.0125,.025,.975,.9875],axis=0)
    result = {}
    for i,name in enumerate(MODELS[:2]):
        columns = {}
        for j,outcome in enumerate(FIELDS):
            at = i*4+j
            series = points[:,at]
            scale = 100 if j!=3 else 1
            a,b,c,d = [round(float(v)*scale,7) for v in bounds[:,at]]
            columns[outcome] = dict(delta=round(float(series.sum())*scale/n,7),
                ci95=[b,c],ci975=[a,d],positive=int((series>0).sum()),
                negative=int((series<0).sum()),equal=int((series==0).sum()))
        result["private minus "+name] = columns
    return result,k


def summary(rows):
    tests,k = paired(rows)
    n = len(rows)
    model = {}
    real = [r[2] for r in rows if r[2][0]]
    zero = [r[1][0] for r in rows if r[2][0]>0 and r[2][1]==0]
    for i,name in enumerate(MODELS):
        values = [v[i] for d,v,info in rows]
        sums = [sum(map(float,col)) for col in zip(*values)]
        regret = sum(float(Q(v[i+1],v[0])) for v in real)
        model[name] = dict(F1=round(sums[0]*100/n,7),EM=round(sums[1]*100/n,7),
            complete_hits=round(sums[2],8),mean_words=round(sums[3]/n,7),
            regret_percent=round(100*regret/len(real),9) if real else None)
    return dict(n=n,dialogs=k,models=model,paired=tests,risk_defined=len(real),
        strict_private_benefit=sum(r[3]<r[2] for r in real),positive_mixed=sum(r[3]>0 for r in real),
        joint_zero=dict(n=len(zero),missed=sum(x[2]==0 for x in zero),imperfect_answer=sum(x[1]==0 for x in zero)),
        mixed_support=dict(Counter(str(r[2][4]) for r in rows)),
        main_lower_positive=tests["private minus minimax"]["F1"]["ci975"][0]>0)


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--record",action="store_true")
    args = ap.parse_args()
    report,parent = completed()
    tok = ref.Tokenizer()
    result = {}
    for tag in io.TAGS:
        book = io.build(tag)
        items,certificate = checked(tag,book,tok,report["metadata"][tag])
        rows = score(tag,book,items)
        assert len(rows)==dict(quac=4935,coqa=2588)[tag]
        original = parent["results"][tag]["models"]["X.D"]
        assert sum(r[1][0][2] for r in rows)==original["hits"]
        assert sum(r[1][0][3] for r in rows)==original["words"]
        assert sum(r[1][0][1] for r in rows)==original["EM_count"]
        assert round(float(sum(r[1][0][0] for r in rows)*100/len(rows)),6)==original["F1"]
        computed = summary(rows)
        assert computed==report["results"][tag]
        certificate.update(n=computed["n"],dialogs=computed["dialogs"],matched_statistics=True)
        result[tag] = certificate
        print("PASS",tag,certificate,flush=True)
        tok.offsets.cache_clear()
    assert (report,parent)==completed()
    out = dict(result_sha256=io.digest(RISK/"results.json",True),
               audit_sha256=io.digest(Path(__file__),True),datasets=result)
    dest = HERE/"audit.json"
    if args.record:
        with dest.open("xb") as f:
            f.write((json.dumps(out,indent=2)+"\n").encode())
    else:
        assert json.loads(dest.read_bytes())==out


if __name__=="__main__":
    main()
