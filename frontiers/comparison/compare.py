"""Compare three released rankings on exactly the BEIR FEVER test split."""
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import log2
from pathlib import Path
import sys

from fetch_rank import CACHE, ROOT, FILES, targets, get, need
from coupled import finish, advantage, interval, relaxed, reciprocal
sys.path.insert(0,str(ROOT.parent/"evidence"))
from evidence_bounds import Margins, qrels_bounds
from sources import load_inputs, group_indices

K=(1,3,5,10,20,50,100)
MODELS=("mistral","multi","bm25")
PAIRS=tuple(combinations(MODELS,2))
INFO=("binary","shortest","margins")
EXPECTED={"mistral":"84a5aea46e6490c093f5ed26c562cf8557a1071ca663316008bcf8d804a3d7d9",
          "multi":"4a171eefee921ba7c373aa23462554f44ebf23b05c6e74e77fbad186712c593d"}
DISCOUNT=[0]+[1/log2(i+1) for i in range(1,101)]


def paired_rankings():
    rec,splits,qrels,bm=load_inputs(offline=True)
    gold=targets()
    runs={name:get(name,gold) for name in FILES}
    for name,digest in EXPECTED.items():
        need(sha256((CACHE/(name+".json")).read_bytes()).hexdigest()==digest,"rankings changed")
    need(gold.keys()==splits["test"],"missing queries")
    for q in sorted(gold,key=int):
        index,rows=group_indices(rec[q],True)
        need(index.keys()==gold[q]==qrels[q],"document mismatch")
        ranks={m:tuple(runs[m][q].get(t,101) for t in index) for m in runs}
        ranked={t:pos for pos,(t,_) in enumerate(bm[q],1)}
        ranks["bm25"]=tuple(ranked.get(t,101) for t in index)
        need(all(len(r)==len(index) for r in ranks.values()),"rank dimensions")
        yield q,rec[q]["label"],rows,ranks


def add_bounds(acc, key, d, bounds):
    lo,hi=bounds
    need(lo<=d<=hi,"actual comparison outside bounds")
    acc[key+"_low"]+=lo
    acc[key+"_high"]+=hi
    acc[key+"_variable"]+=int(lo!=hi)
    acc[key+"_admits_both_signs"]+=int(lo<0<hi)


def run():
    single={k:{m:Counter() for m in MODELS} for k in K}
    diff={k:{a+"-"+b:Counter() for a,b in PAIRS} for k in K}
    joint={a+"-"+b:Counter() for a,b in PAIRS}
    reciprocal_sum={m:Fraction() for m in MODELS}
    sample={}
    counts=Counter()
    for q,label,rows,ranks in paired_rankings():
        counts[label]+=1
        n=len(ranks["multi"])
        minsize=min(map(len,rows))
        counts["multi_page"]+=int(n>1)
        counts["multiple_lines"]+=int(len(rows)>1)
        costs={m:finish(rows,r) for m,r in ranks.items()}
        for m,c in costs.items():
            reciprocal_sum[m]+=reciprocal(c)
        limits=Margins.of(rows)
        fn={"binary":lambda a,b:qrels_bounds(n,a,b),
             "shortest":lambda a,b:qrels_bounds(n,a,b,minsize),
             "margins":limits.paired}
        for k in K:
            items={m:frozenset(i for i,t in enumerate(r) if t<=k) for m,r in ranks.items()}
            for m,r in ranks.items():
                v=single[k][m]
                a=items[m]
                good=costs[m]<=k
                need(good==any(g<=a for g in rows),"hit identity")
                v["complete"]+=int(good)
                v["any"]+=int(bool(a))
                v["all"]+=int(len(a)==n)
                v["recall_sum"]+=Fraction(len(a),n)
                v["ndcg_sum"]+=sum(DISCOUNT[t] for t in r if t<=k)/sum(DISCOUNT[1:min(n,k)+1])
            for m,j in PAIRS:
                x,y=items[m],items[j]
                v=diff[k][m+"-"+j]
                d=int(costs[m]<=k)-int(costs[j]<=k)
                v["complete_difference"]+=d
                v["left_only"]+=int(d>0)
                v["right_only"]+=int(d<0)
                for key in INFO:
                    add_bounds(v,key,d,fn[key](x,y))
        for m,j in PAIRS:
            tag=m+"-"+j
            a,b=ranks[m],ranks[j]
            actual=advantage(rows,a,b)
            v=joint[tag]
            v["observed"]+=actual
            for name in INFO:
                if n==1:
                    low=high=l0=h0=actual
                else:
                    low,high=interval(a,b,s=minsize if name=="shortest" else 1,
                                        margins=limits if name=="margins" else None)
                    l0,h0=relaxed(a,b,fn[name])
                need(l0<=low<=actual<=high<=h0,(q,tag,name,"impossible range"))
                add_bounds(v,name,actual,(low,high))
                v[name+"_separate_cutoffs_low"]+=l0
                v[name+"_separate_cutoffs_high"]+=h0
                v[name+"_strict"]+=int(l0<low or high<h0)
                if (l0<low or high<h0) and name not in sample:
                    sample[name]=dict(qid=q,systems=tag,a=a,b=b,
                            actual=str(actual),common=[str(low),str(high)],separate=[str(l0),str(h0)])
    n=sum(counts[k] for k in ("SUPPORTS","REFUTES"))
    need(n==6666 and single[10]["bm25"]["complete"]==4604,"split disagreement")
    for k in K:
        for v in single[k].values():
            v["recall"]=round(float(v.pop("recall_sum")/n),9)
            v["ndcg"]=round(v.pop("ndcg_sum")/n,9)
        for m,j in PAIRS:
            v=diff[k][m+"-"+j]
            need(v["complete_difference"]==single[k][m]["complete"]-single[k][j]["complete"],
                 "aggregate disagreement")
    def avg(d):
        return {k:(round(float(v/n),10) if isinstance(v,Fraction) else v) for k,v in d.items()}
    return dict(n=n,composition=dict(counts),count_metrics=single,difference_counts=diff,
                reciprocal_means=avg(reciprocal_sum),
                paired_reciprocal_means_and_counts={k:avg(v) for k,v in joint.items()},
                examples_of_looseness=sample)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    data=run()
    path=ROOT/"results.json"
    raw=(json.dumps(data,sort_keys=True,indent=2,allow_nan=False)+"\n").encode()
    if args.write:
        path.write_bytes(raw)
    need(raw==path.read_bytes(),"comparison drift")
    print("PASS",data["n"],data["count_metrics"][10])
    print(data["difference_counts"][10]["mistral-multi"])
    print(data["paired_reciprocal_means_and_counts"]["mistral-multi"])
