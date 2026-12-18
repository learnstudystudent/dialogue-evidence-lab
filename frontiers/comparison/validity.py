"""Descriptive sensitivity to data source and number of items. No training."""
import argparse
from collections import Counter
from importlib.util import spec_from_file_location,module_from_spec
import json
from compare import ROOT, paired_rankings, PAIRS, MODELS, load_inputs, group_indices, qrels_bounds
from markers import Marker
from principal import Principal, minima
from sidecar import encode, decode

spec=spec_from_file_location("cross_markers",ROOT.parent/"marker_transfer/check.py")
other=module_from_spec(spec)
spec.loader.exec_module(other)


def projection(families):
    levels={k:Counter() for k in ("n2","n3plus","multi")}
    cases={}
    for f in families:
        rows=tuple(frozenset(g) for g in f)
        u=frozenset.union(*rows)
        n=len(u)
        if n==1:
            continue
        ms=minima(rows)
        key=str(len(cases))
        cases[key]=tuple(tuple(map(str,g)) for g in rows)
        d=dict(principal=int(len(ms)==1 or n==2),
               only_one_minimum=int(len(ms)==1),units=1,
               loss_of_union=int(frozenset.union(*ms)!=u),bits=n)
        for k in ("required","sufficient"):
            b=Marker.encode(rows,k)
            d[k]=int(n==2 or len(u-b.marked)<=1)
        for band in ("multi","n2" if n==2 else "n3plus"):
            levels[band].update(d)
    u={q:frozenset(t for g in gs for t in g) for q,gs in cases.items()}
    sizes={}
    for k in ("principal","hybrid","indexed","exact"):
        b=encode(cases,k)
        sizes[k]=len(b)
        solvers=decode(b,u)
        for q,f in cases.items():
            solver=solvers[q]
            if isinstance(solver,Principal):
                assert Principal.encode(f)==solver and (k=="principal" or solver.group or len(u[q])==2)
            else:
                assert set(minima(f))==set(solver.family)
    assert len(encode(cases))==min(sizes[k] for k in ("hybrid","indexed","exact"))
    return dict(levels=levels,sidecar_bytes_including_69=sizes)


def ranking_check():
    totals={n:{a+"-"+b:{m:[[0,0,0,0] for _ in range(100)]
                        for m in ("binary","required","sufficient","principal")}
               for a,b in PAIRS} for n in ("n2","n3plus")}
    for _,_,rows,ranks in paired_rankings():
        n=len(ranks["multi"])
        if n==1:
            continue
        lev=totals["n2" if n==2 else "n3plus"]
        solvers={m:Marker.encode(rows,m) for m in ("required","sufficient")}
        solvers["principal"]=Principal.encode(rows)
        for k in range(1,101):
            seen={m:{i for i,r in enumerate(ranks[m]) if r<=k} for m in MODELS}
            actual={m:int(any(g<=seen[m] for g in rows)) for m in MODELS}
            for a,b in PAIRS:
                x,y=seen[a],seen[b]
                d=actual[a]-actual[b]
                for m,v in lev[a+"-"+b].items():
                    lo,hi=(qrels_bounds(n,x,y,smallest=1) if m=="binary" else solvers[m].paired(x,y))
                    assert lo<=d<=hi
                    cur=v[k-1]
                    cur[0]+=lo
                    cur[1]+=hi
                    cur[2]+=d
                    cur[3]+=int(lo!=hi)
    ref=json.loads((ROOT/"marker_results.json").read_bytes())["multi_page_rows"]
    ref.update(json.loads((ROOT/"principal_results.json").read_bytes())["multi_page_rows"])
    summary={}
    for band,cohort in totals.items():
        summary[band]={}
        for tag,results in cohort.items():
            summary[band][tag]={}
            for m,rows in results.items():
                z=[list(map(sum,zip(a,b))) for a,b in zip(totals["n2"][tag][m],totals["n3plus"][tag][m])]
                assert z==[r[:4] for r in ref[m][tag]]
                summary[band][tag][m]=dict(at10=rows[9],actual_positive=sum(r[2]>0 for r in rows),
                    actual_zero=sum(r[2]==0 for r in rows),actual_negative=sum(r[2]<0 for r in rows),
                    positive=sum(r[0]>0 for r in rows),negative=sum(r[1]<0 for r in rows),
                    contains_zero=sum(r[0]<=0<=r[1] for r in rows))
    return dict(fields=["lower","upper","actual","variable"],summary=summary,rows=totals)


def main():
    if not __debug__:
        raise RuntimeError("run without optimization")
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    opts=ap.parse_args()
    records,splits,_,_=load_inputs(offline=True)
    out={"fever_"+s:projection(group_indices(records[q],True)[1] for q in sorted(splits[s]))
         for s in ("test","dev")}
    for name in ("feverous","scifact"):
        out[name]=projection(other.project(name)[0])
    for name,p in out.items():
        print(name,p["levels"]["n3plus"],p["sidecar_bytes_including_69"])
    v=ranking_check()
    print(v["summary"]["n3plus"]["multi-bm25"])
    blob=(json.dumps(dict(scope="post-hoc",structural=out,fever_test=v),
                     sort_keys=True,separators=(",",":"))+"\n").encode()
    p=ROOT/"validity.json"
    if opts.write:
        p.write_bytes(blob)
    assert p.read_bytes()==blob
    print("PASS",len(blob))


if __name__=="__main__":
    main()
