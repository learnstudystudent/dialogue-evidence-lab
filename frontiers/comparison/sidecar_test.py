"""Local corruption, roundtrip and real storage checks. No raw files exported."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from zlib import compress
from sidecar import SCHEMES, LOSSLESS, encode, decode, compare, catalog, read_json, number
from markers import Marker
from principal import Principal, minima


ROOT=Path(__file__).resolve().parent


def need(ok,why):
    if not ok:
        raise ValueError(why)


def local_checks():
    failures=0

    def reject(fun,*args):
        nonlocal failures
        try:
            fun(*args)
        except ValueError:
            failures+=1
            return
        raise AssertionError(f"corruption not rejected: {fun.__name__}")

    def resigned(b):
        return b+sha256(b).digest()
    g={"文":[["文","a"],["a","c"]],"only":[["one"]]}
    u={"文":["a","文","c"],"only":["one"]}
    s={"universe":u,"left":{"文":["z","a","c"],"only":[]},
       "right":{"文":["c","文"],"only":[]}}
    need(encode(g)==min((encode(g,t) for t in LOSSLESS),key=len),'bad automatic format')
    for kind in SCHEMES:
        b=encode(g,kind)
        need(b==encode({"only":[["one"]],"文":[["c","a"],["a","文"],["a","文"]]},kind),"order sensitive")
        v=compare(b,s,3)
        need(v["lower"]==(-1 if kind in ("sufficient","principal") else 1) and v["upper"]==1,"bad example")
        reject(decode,b+b"\0",u)
        reject(decode,b[:-1]+bytes([255-b[-1]]),u)
        reject(decode,b,{**u,"文":["b","a","c"]})
        reject(decode,b,{"文":u["文"]})
        reject(decode,resigned(b[:4]+b"\xff"+b[5:-32]),u)
        reject(decode,resigned(b[:-33]),u)
        reject(decode,resigned(b[:-32]+b"\0"),u)
        reject(compare,b,s,False)
        reject(compare,b,s,0)
        reject(compare,b,{**s,"right":{"文":[]}},3)
        reject(compare,b,{**s,"left":{"文":["a","a"],"only":[]}},3)
        if kind not in ("exact","hybrid"):
            reject(decode,resigned(b[:37]+b"\x80"),u)
        if kind=="indexed":
            reject(decode,resigned(b[:37]+b"\x12"),u)
        if kind=="exact":
            for p in (b"\x01\x00", b"\x01\x08", b"\x02\x02\x02", b"\x02\x02\x03",
                      b"\x81\x00\x01",b"\x01\x80",b"\x00"):
                reject(decode,resigned(b[:37]+p),u)
        for invalid in ({}, {"q":[]},{"q":[[]]}, {"q":[["a","a"]]}, {"q":[[1]]}):
            reject(encode,invalid,kind)
    reject(encode,g,"invalid")
    with TemporaryDirectory() as d:
        f=Path(d)/"bad.json"
        f.write_bytes(b'{"q": {}, "q": {}}')
        reject(read_json,f)
    tested=0
    for n,count in enumerate([1,4,18,166],1):
        required=set()
        items=tuple(map(str,range(n)))
        universe={"q":items}
        masks=[frozenset(t for j,t in enumerate(items) if m>>j&1) for m in range(1<<n)]
        need(len(catalog(n))==count,"incorrect catalog")
        for entries in catalog(n):
            rows=[masks[j] for j in entries]+[masks[-1]]
            for kind in LOSSLESS:
                b=encode({"q":rows},kind)
                solver=decode(b,universe)["q"]
                if kind=="indexed":
                    required.add(b)
                for x in masks:
                    hit=int(any(g<=x for g in rows))
                    need(solver.single(x)==(hit,hit),"truth table mismatch")
                    tested+=1
        need(len(required)==count,"catalog collision")
    items=[f"doc{i:02}" for i in range(20)]
    for kind in LOSSLESS:
        g={"a":[items,items[::2],items[1::2]],"b":[["x","y"]],"c":[["t"]]}
        v=decode(encode(g,kind),{"a":items,"b":["x","y"],"c":["t"]})
        need(v["a"].single(set(items[1::2]))==(1,1) and v["a"].single(set(items[:3]))==(0,0),"wide masks")
    print("PASS",failures,"negative checks;",tested,"catalog truth values")


def score(ranks,docs):
    row=["\0gap"+str(j) for j in range(10)]
    need(not set(row).intersection(docs),"placeholder collision")
    for doc,r in zip(docs,ranks):
        if r<=10:
            need(row[r-1].startswith("\0gap"),"duplicate top-10 position")
            row[r-1]=doc
    return row


def real_checks():
    from compare import paired_rankings
    from fetch_rank import targets
    gold=targets()
    groups={}
    rankings={name:{} for name in ("multi","bm25","mistral")}
    counts=Counter()
    recover={k:Counter() for k in SCHEMES[:2]}
    covered=Counter()
    sole,refined=Counter(),Counter()
    extras=Counter()
    for q,label,rows,ranks in paired_rankings():
        docs=sorted(gold[q])
        f=tuple(frozenset(docs[j] for j in g) for g in rows)
        groups[q]=f
        n=len(docs)
        counts[n]+=1
        for name,by_query in rankings.items():
            r=by_query[q]=score(ranks[name],docs)
            if n>1 and any(row<=set(r) for row in f):
                covered[name]+=1
        if n>1:
            ms=minima(f)
            if len(ms)==1:
                sole[n]+=1
            elif n>2:
                refined[n]+=1
            if len(frozenset.union(*ms))<n:
                extras[n]+=1
            for scheme in recover:
                mk=Marker.encode(f,scheme)
                if n<=2 or len(mk.universe-mk.marked)<=1:
                    recover[scheme][n]+=1
    ref=json.loads((ROOT/"marker_results.json").read_bytes())
    ref["summary"].update(json.loads((ROOT/"principal_results.json").read_bytes())["summary"])
    multi={q for q in gold if len(gold[q])>1}
    nflags=sum(len(gold[q]) for q in multi)
    need(len(multi)==847 and nflags==2118,"cohort changed")
    sizes={}
    for kind in SCHEMES:
        b=encode(groups,kind)
        need(b==encode({q:tuple(reversed(r)) for q,r in reversed(list(groups.items()))},kind),"noncanonical")
        payload=b[37:-32]
        sizes[kind]=dict(file_bytes=len(b),payload_bytes=len(payload),
                         zlib_payload_bytes=len(compress(payload,9)),file_sha256=sha256(b).hexdigest())
        for scope,qs in (("multi",multi),("full",set(gold))):
            blob=b if scope=="full" else encode({q:groups[q] for q in qs},kind)
            need(blob[37:-32]==payload,"singletons must not need extra storage")
            for l,r in (("multi","bm25"),("mistral","multi"),("mistral","bm25")):
                spec={key:{q:src[q] for q in qs} for key,src in (
                        ("universe",gold),("left",rankings[l]),("right",rankings[r]))}
                got=compare(blob,spec,10)
                tag=l+"-"+r
                expected=ref["summary"][kind if kind not in LOSSLESS else "binary"][tag]["at10"]
                shift=ref["single_page_difference"][tag][9] if scope=="full" else 0
                if kind in LOSSLESS:
                    low=high=expected["actual_difference"]
                    u=0
                else:
                    low,high,u=[expected[k] for k in ("difference_low","difference_high","variable_pairs")]
                need(got==dict(queries=len(qs),lower=low+shift,upper=high+shift,variable=u,
                               verdict="left" if low+shift>0 else "undetermined"),"sidecar mismatch")
    need(len(encode(groups))==min(sizes[k]['file_bytes'] for k in LOSSLESS),'bad real file size')
    return dict(query_histogram=counts,complete_at_10_multi=covered,required_flag_bits=nflags,
                hidden_page_if_reduce=dict(by_n=extras,total=sum(extras.values())),
                principal_single_or_two=len(multi)-sum(refined.values()),
                principal_single_minimal=dict(by_n=sole,total=sum(sole.values())),
                principal_explicit=dict(by_n=refined,total=sum(refined.values())),
                recover_all_prefixes_multi={k:dict(by_n=v,total=sum(v.values())) for k,v in recover.items()},
                sizes=sizes,overhead=69,comparisons=len(SCHEMES)*6)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--test-only",action="store_true")
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    local_checks()
    if not args.test_only:
        v=real_checks()
        out=ROOT/"storage.json"
        blob=(json.dumps(v,indent=2,sort_keys=True)+"\n").encode()
        if args.write:
            out.write_bytes(blob)
        need(out.read_bytes()==blob,"storage results changed")
        print("PASS",blob.decode())
