"""Post-hoc only. Do singleton queries mask uncertainty due to grouping?

All cutoffs and only the supplied fixed strata are reported. The controlled
primary comparison in PROTOCOL.md is intentionally unchanged.
"""
import argparse
import json
from compare import PAIRS, K, paired_rankings, ROOT, finish, need


def evaluate():
    # Each signed curve is represented by its change points for efficiency.
    labels=("all","one_relevant","at_least_two_relevant","multiple_required",
            "at_least_two_with_a_singleton")
    panels={k:{"n":0,"intervals":{u+"-"+v:[[0]*5 for i in range(102)] for u,v in PAIRS}} for k in labels}
    for q,label,family,scores in paired_rankings():
        n=len(scores["multi"])
        sizes=[len(g) for g in family]
        s=min(sizes)
        groups=["all","one_relevant"] if n==1 else [
            "all","at_least_two_relevant","multiple_required" if s>1 else "at_least_two_with_a_singleton"]
        for panel in groups:
            panels[panel]["n"]+=1
        first={m:finish(family,r) for m,r in scores.items()}
        for u,v in PAIRS:
            a,b=scores[u],scores[v]
            tag=u+"-"+v
            start=sorted({i for i in (*a,*b) if i<=100})
            previous=[0]*5
            for k in start:
                hit1={i for i,x in enumerate(a) if x<=k}
                hit2={i for i,x in enumerate(b) if x<=k}
                def best(x,y,l):
                    if len(y)==n and len(x)<l:
                        return -1
                    return int(len(x)>=l and not x.issubset(y))
                row=[int(first[u]<=k)-int(first[v]<=k),-best(hit2,hit1,1),best(hit1,hit2,1),
                     -best(hit2,hit1,s),best(hit1,hit2,s)]
                need(row[1]<=row[3]<=row[0]<=row[4]<=row[2],"invalid bounds")
                for name in groups:
                    d=panels[name]["intervals"][tag][k]
                    for j in range(5):
                        d[j]+=row[j]-previous[j]
                previous=row
    ref=json.loads((ROOT/"results.json").read_bytes())
    summary={}
    for name,d in panels.items():
        summary[name]={"n":d["n"],"runs":{}}
        for tag,curve in d["intervals"].items():
            lines=[]
            for k in range(1,101):
                y=curve[k]=[u+v for u,v in zip(curve[k-1],curve[k])]
                if name=="all" and k in K:
                    z=ref["difference_counts"][str(k)][tag]
                    need(y==[z[a] for a in ("complete_difference","binary_low","binary_high",
                                "shortest_low","shortest_high")],"primary and sensitivity diverge")
                lines.append(y)
            margin=min(z[1] for z in lines)
            summary[name]["runs"][tag]=dict(
                worst_binary_lower=margin,cutoffs_attaining_minimum=[i+1 for i,z in enumerate(lines) if z[1]==margin],
                binary_sign_ambiguous=sum(z[1]<0<z[2] for z in lines),
                size_sign_ambiguous=sum(z[3]<0<z[4] for z in lines),
                rows=lines)
    return dict(analysis="post-hoc sensitivity, rank cutoffs 1..100 in order",
                fields=["observed","binary_low","binary_high","shortest_low","shortest_high"],panels=summary)


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--write",action="store_true")
    opts=cli.parse_args()
    r=evaluate()
    path=ROOT/"sensitivity.json"
    blob=json.dumps(r,sort_keys=True,separators=(",",":"))+"\n"
    if opts.write:
        path.write_bytes(blob.encode())
    need(blob.encode()==path.read_bytes(),"post-hoc sensitivity changed")
    for k,v in r["panels"].items():
        print(k, v["n"], {p:[d["rows"][9],d["worst_binary_lower"],d["binary_sign_ambiguous"]] for p,d in v["runs"].items()})
