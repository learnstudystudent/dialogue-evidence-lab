"""Post-hoc metadata stress test on frozen ranked lists."""
from collections import Counter
from functools import partial
import argparse,json
from markers import Marker
from principal import Principal
from compare import K, PAIRS, MODELS, ROOT, need, qrels_bounds, finish, paired_rankings

SCHEMES=("binary","one_bit_per_query","shortest","required","sufficient")
KEYS=["difference_low","difference_high","actual_difference","variable_pairs"]+[
    m+"_uncertain" for m in MODELS]


def compute(schemes=SCHEMES):
    curves={name:{m+"-"+j:[[0]*len(KEYS) for k in range(101)] for m,j in PAIRS}
            for name in schemes}
    singles={m+"-"+j:[0]*101 for m,j in PAIRS}
    counter=Counter()
    for q,label,rows,ranking in paired_rankings():
        n=len(ranking["multi"])
        if n==1:
            counter["one"]+=1
            for m,j in PAIRS:
                if ranking[m][0]<=100:
                    singles[m+"-"+j][ranking[m][0]]+=1
                if ranking[j][0]<=100:
                    singles[m+"-"+j][ranking[j][0]]-=1
            continue
        counter["multi"]+=1
        counter["additional_bits_per_item_flag"]+=n
        s=min(map(len,rows))
        known={name:Marker.encode(rows,name) for name in ("required","sufficient")}
        if "principal" in schemes:
            known["principal"]=Principal.encode(rows)
        floors={"binary":1,"one_bit_per_query":min(s,2),"shortest":s}
        f={name:partial(qrels_bounds,n,smallest=lim) for name,lim in floors.items()}
        f.update({name:o.paired for name,o in known.items()})
        previous={}
        first={m:finish(rows,r) for m,r in ranking.items()}
        for k in sorted({x for order in ranking.values() for x in order if x<=100}):
            visible={m:frozenset(i for i,r in enumerate(a) if r<=k) for m,a in ranking.items()}
            true={m:int(r<=k) for m,r in first.items()}
            for name in schemes:
                paired=f[name]
                if name in known:
                    one=known[name].single
                else:
                    floor=floors[name]
                    one=lambda x:(int(len(x)==n),int(len(x)>=floor))
                uncertain=[]
                for m in MODELS:
                    l,h=one(visible[m])
                    need(l<=true[m]<=h,"individual infeasible")
                    uncertain.append(int(l<h))
                for m,j in PAIRS:
                    x,y=visible[m],visible[j]
                    tag=m+"-"+j
                    a,b=paired(x,y)
                    d=true[m]-true[j]
                    need(a<=d<=b,"pair infeasible")
                    if name in known:
                        if b==1:
                            need(known[name].winning_family(x,y),"no upper witness")
                        if a==-1:
                            need(known[name].winning_family(y,x),"no lower witness")
                    cur=[a,b,d,int(a!=b),*uncertain]
                    old=previous.get((name,tag),[0]*len(KEYS))
                    delta=curves[name][tag][k]
                    for z,value in enumerate(cur):
                        delta[z]+=value-old[z]
                    previous[name,tag]=cur
    need(counter["one"]+counter["multi"]==6666,"missing query")
    reference=json.loads((ROOT/"sensitivity.json").read_bytes())["panels"]
    for tag,row in singles.items():
        for k in range(1,101):
            row[k]+=row[k-1]
        del row[0]
    summary={}
    for name in schemes:
        summary[name]={}
        for tag,curve in curves[name].items():
            for k in range(1,101):
                row=curve[k]=[a+b for a,b in zip(curve[k-1],curve[k])]
                lo,hi,d=row[:3]
                single=singles[tag][k-1]
                need(lo<=d<=hi,"corrupt totals")
                ref=reference["at_least_two_relevant"]["runs"][tag]["rows"][k-1]
                need(d==ref[0] and d+single==reference["all"]["runs"][tag]["rows"][k-1][0],
                     "comparison misalignment")
                if name=="binary":
                    need([lo,hi]==ref[1:3],"bad binary baseline")
                if name=="shortest":
                    need([lo,hi]==ref[3:5],"bad shortest baseline")
            del curve[0]
            summary[name][tag]=dict(
                multi_zero_in_bounds=sum(r[0]<=0<=r[1] for r in curve),
                multi_ambiguous_sign=sum(r[0]<0<r[1] for r in curve),
                all_zero_in_bounds=sum(r[0]+s<=0<=r[1]+s for r,s in zip(curve,singles[tag])),
                at10=dict(zip(KEYS,curve[9])))
    return dict(analysis="post-hoc. Multi-page rows in order k=1..100. Add single-page difference to both endpoints and actual to get the full cohort.",
                fields=KEYS,cutoffs=list(K),cohorts=counter,summary=summary,
                multi_page_rows=curves,single_page_difference=singles)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    ap.add_argument("--principal",action="store_true")
    args=ap.parse_args()
    result=compute(("principal",) if args.principal else SCHEMES)
    out=ROOT/("principal_results.json" if args.principal else "marker_results.json")
    raw=(json.dumps(result,sort_keys=True,separators=(",",":"))+"\n").encode()
    if args.write:
        out.write_bytes(raw)
    need(out.read_bytes()==raw,"metadata comparison changed")
    print("PASS",result["cohorts"])
    for name,r in result["summary"].items():
        print(name,r["multi-bm25"])
