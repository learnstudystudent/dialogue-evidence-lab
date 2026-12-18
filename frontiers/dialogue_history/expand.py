"""Add document neighbors to a ranked list. Only the standard library is needed.

Run "python -B expand.py demo" or "python -B expand.py compare input.json".
Input: JSON mapping of doc IDs to ordered arrays of [span ID, word count],
plus unique [doc, span] pairs in retrieval order. Counts are nonnegative ints.
Use "limit_to_baseline_words":true to enforce the same original word ceiling.
"""
import argparse,json
from pathlib import Path
from windows import select

STEPS={"symmetric":(0,-1,1),"forward":(0,1,2),"backward":(0,-1,-2)}


def prepare(spec):
    if type(spec) is not dict or not {"documents","ranking"}<=set(spec) or set(spec)-{
            "documents","ranking","budget","limit_to_baseline_words"}:
        raise ValueError("need documents and ranking, optional budget and limit_to_baseline_words")
    docs=spec["documents"]
    if type(docs) is not dict or not docs:
        raise ValueError("need nonempty document map")
    pos={}
    names={}
    cost={}
    sizes={}
    for d,items in docs.items():
        if type(d) is not str or not d or type(items) is not list or not items:
            raise ValueError("need string document IDs and nonempty arrays")
        sizes[d]=len(items)
        for j,pair in enumerate(items):
            if type(pair) is not list or len(pair)!=2:
                raise ValueError("expected [span ID, word count]")
            s,n=pair
            if type(s) is not str or not s or type(n) is not int or n<0 or (d,s) in pos:
                raise ValueError("bad span ID, duplicate, or invalid cost")
            pos[d,s]=(d,j)
            names[d,j]=(d,s)
            cost[d,j]=n
    if type(spec["ranking"]) is not list:
        raise ValueError("ranking must be an ordered array")
    anchors=[]
    for pair in spec["ranking"]:
        if (type(pair) is not list or len(pair)!=2 or not all(type(t) is str for t in pair)
                or tuple(pair) not in pos):
            raise ValueError("unknown document or span")
        anchors.append(pos[tuple(pair)])
    k=spec.get("budget",10)
    capped=spec.get("limit_to_baseline_words",False)
    if (type(k) is not int or k<1 or len(anchors)<k or len(set(anchors))!=len(anchors)
            or type(capped) is not bool):
        raise ValueError("invalid budget, duplicate ranking, or malformed word option")
    return anchors,names,cost,sizes,k,capped


def extend(anchors,sizes,k,steps):
    row=[]
    seen=set()
    for d,p in anchors:
        for offset in steps:
            pos=p+offset
            if 0<=pos<sizes[d] and (d,pos) not in seen:
                seen.add((d,pos))
                row.append((d,pos))
                if len(row)==k:
                    return row
    raise ValueError("need more centers")


def compare(spec):
    anchors,names,cost,size,k,capped=prepare(spec)
    raw={"baseline":anchors[:k],**{m:extend(anchors,size,k,o) for m,o in STEPS.items()}}
    if k==10 and len(anchors)>=20:
        choices,_=select(anchors[:20],size)
        if choices["W"]!=raw["symmetric"]:
            raise ValueError("window mismatch")
        raw.update(protected=choices["P"],greedy=choices["J"],optimized=choices["D"])
    cap=sum(cost[x] for x in anchors[:k])
    out={}
    for m,items in raw.items():
        used=0
        kept=[]
        for x in items:
            if not capped or used+cost[x]<=cap:
                kept.append(names[x])
                used+=cost[x]
        out[m]=dict(chosen=kept,words=used)
    return dict(budget=k,baseline_words=cap,limit_to_baseline_words=capped,methods=out)


def example():
    return {"documents":{"doc1":[["a",3],["b",6],["c",4],["d",8]],
                         "doc2":[["a",5],["b",4]]},
            "ranking":[["doc1","b"],["doc2","a"],["doc1","a"],["doc1","d"]],"budget":3}


def tests():
    s=example()
    v=compare(s)
    assert v["methods"]["forward"]["chosen"]==[("doc1","b"),("doc1","c"),("doc1","d")]
    assert v["methods"]["backward"]["chosen"]==[("doc1","b"),("doc1","a"),("doc2","a")]
    limited=compare({**s,"limit_to_baseline_words":True})
    assert limited["baseline_words"]==14 and limited["methods"]["forward"]["words"]==10
    for bad in ({"budget":0},{"budget":True},{"budget":5},{"limit_to_baseline_words":1},
                {"documents":{"doc1":[["a",1],["a",2]]}},{"ranking":[["doc2","a"]]*3},
                {"ranking":[["doc1","unknown"]]}):
        try:
            compare({**s,**bad})
        except ValueError:
            continue
        raise AssertionError("bad input accepted")
    h={"documents":{"q":[[str(i),i] for i in range(21)]},
       "ranking":[["q",str(i)] for i in range(20)]}
    assert all(len(v["chosen"])==10 for v in compare(h)["methods"].values())
    print("PASS local selection API")


def unique(pairs):
    d=dict(pairs)
    if len(d)!=len(pairs):
        raise ValueError("duplicate key")
    return d


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    jobs=cli.add_subparsers(dest="command",required=True)
    jobs.add_parser("demo")
    jobs.add_parser("check")
    jobs.add_parser("compare").add_argument("input",type=Path)
    args=cli.parse_args()
    if args.command=="check":
        tests()
    else:
        try:
            spec=example() if args.command=="demo" else json.loads(args.input.read_bytes(),object_pairs_hook=unique)
            print(json.dumps(compare(spec),ensure_ascii=False,indent=2))
        except (OSError,ValueError) as err:
            cli.error(str(err))
