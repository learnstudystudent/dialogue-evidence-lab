"""Materialise an offline, script-free-of-network finite state demo of the Python API."""
import argparse
from itertools import combinations,product
import json
from pathlib import Path
from engine.review import audit

ROOT=Path(__file__).resolve().parents[1]
HERE=ROOT/"phase3"
CASES=("order","release","locked")
SCOPES=("outputs","bindings")
BUDGETS=(0,1,None)


def confirm(x,answer):
    p=x["draft"].copy()
    for i,v in answer.items():
        if v is None:
            p.pop(i,None)
        else:
            p[i]=v
    return p


def brute(x,r):
    """Replay the original equations, independently of chain and cut algorithms."""
    b=x["values"]
    def run(p,f):
        z={}
        for j in b:
            v=f.get(j,p.get(j))
            z[j]=v if v is not None else b[j]+sum(w*(z[i]-b[i]) for i,w in x["parents"].get(j,{}).items())
        return {t:z[t] for t in x["targets"]}
    d=confirm(x,r["answers"])
    assert r["draft"]==d and r["outputs"]==run(d,{})
    records=[]
    for events in product(*([("skip",i,0)]+[
                    ("p",i,v) for v in x["alternatives"].get(i,[]) if i in r["unresolved"] and v!=d.get(i)]+[
                    ("u",i,v) for v in x["future"].get(i,[])] for i in b)):
        private={i:v for tag,i,v in events if tag=="p"}
        future={i:v for tag,i,v in events if tag=="u"}
        if x["budget"] is not None and len(future)>x["budget"]:
            continue
        l,h=run(d,future),run(d|private,future)
        records.append((private,future,l,h))
    def harms(row):
        return bool(row[0]) if r["scope"]=="bindings" else row[2]!=row[3]
    def left(ask):
        return [z for z in records if not set(z[0]).intersection(ask)]
    ask=r["ask"]
    remain=left(ask)
    assert not any(map(harms,remain))
    q=[]
    for size in range(len(ask)):
        for smaller in combinations(r["unresolved"],size):
            options=[z for z in left(smaller) if harms(z)]
            assert options
            p,f,l,h=min(options,key=lambda z:(len(z[0])+len(z[1]),len(z[0])))
            q.append(dict(checked=smaller,private=p,future=f,nominal=l,candidate=h))
    assert len(ask)==r["plan"]["cost"] and r["plan"]["exact"]
    return dict(total=len(records),bad=sum(map(harms,records)),remain=len(remain),failures=q)


def payload():
    cases={}
    for name in CASES:
        x=json.loads((ROOT/"examples"/(name+".json")).read_bytes())
        keys=list(x["alternatives"])
        states={}
        for a in product(range(3),repeat=len(keys)):
            marker="".join(map(str,a))
            answers={i:[None,x["draft"].get(i),x["alternatives"][i][0]][v]
                     for i,v in zip(keys,a) if v}
            for k,scope in product(BUDGETS,SCOPES):
                z=dict(x,scope=scope,budget=k)
                r=audit(z,answers)
                r["evidence"]=brute(z,r)
                states[f"{marker}-{k if k is not None else 'all'}-{scope}"]=r
        cases[name]=dict(spec=x,keys=keys,states=states)
    return cases


def render():
    assets=payload()
    template=(HERE/"demo.template.html").read_text("utf8")
    assert template.count("__TABLE__")==1
    blob=json.dumps(assets,ensure_ascii=False,separators=(",",":"),allow_nan=False)
    doc=template.replace("__TABLE__",blob.replace("<",r"\u003c"))
    return doc.encode(),sum(len(a["states"]) for a in assets.values())


def result(write=False):
    buf,n=render()
    path=HERE/"demo.html"
    if write:
        path.write_bytes(buf)
    if buf!=path.read_bytes():
        raise ValueError("rebuild the interactive demo")
    return dict(verified_states=n,bytes=len(buf))


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    print(result(ap.parse_args().write))
