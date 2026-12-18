"""Stream two public run files. Retain qrel hits only, never the source ranking.

Uses the evidence branch's cache for BEIR test qrels. Download with --fetch,
verify an existing compact cache without network by omitting the flag.
"""
from __future__ import annotations
import argparse
import csv
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import time
import urllib.request

ROOT=Path(__file__).resolve().parent
CACHE=ROOT/".cache"
EV=ROOT.parent/"evidence"/".cache"
BASE=("https://huggingface.co/datasets/mteb/mteb-lite-run-files-e5/resolve/"
      "663c25b950b03453a4e5d31c6b221eb9aabc9266/artifacts/")
FILES={
    "mistral":("run_intfloat_e5-mistral-7b-instruct_FEVER-test.tsv",334300587,
               "e819dc1b564763dc68258f78cb9239a47cbe799833be1c3593d31c452d274121"),
    "multi":("run_intfloat_multilingual-e5-large_FEVER-test.tsv",326285116,
             "94511433956598ea649fff407064151767b921af22c66796b6f9750352fe0321")
}


def need(cond,msg):
    if not cond:
        raise ValueError(msg)


def targets():
    gold={}
    with (EV/"test.tsv").open(encoding="utf8",newline="") as f:
        inp=csv.reader(f,delimiter="\t",quoting=csv.QUOTE_NONE)
        need(next(inp)==["query-id","corpus-id","score"],"bad header")
        for q,t,v in inp:
            need(v=="1" and t not in gold.get(q,{}),"nonbinary/duplicate qrel")
            gold.setdefault(q,set()).add(t)
    need(len(gold)==6666,"incomplete test")
    return gold


def stream(name):
    fn,size,digest=FILES[name]
    step=8388608
    h=sha256()
    tail=b""
    for i in range(0,size,step):
        end=min(size,i+step)-1
        part=f"bytes {i}-{end}/{size}"
        for retry in range(4):
            try:
                req=urllib.request.Request(BASE+fn+f"?download=true&start={i}",
                       headers={"Range":f"bytes={i}-{end}", "Accept-Encoding":"identity"})
                with urllib.request.urlopen(req,timeout=50) as response:
                    need(response.status==206 and response.headers.get("Content-Range")==part,
                         f"bad range {name} {response.status} "+str(response.headers.get("Content-Range")))
                    buf=response.read(step+1)
                    need(len(buf)==end-i+1,"truncated chunk")
                break
            except (OSError, ValueError) as err:
                if retry==3:
                    raise
                print(name, "chunk", i, "retry",retry+1,type(err).__name__,flush=True)
                time.sleep(1+retry)
        h.update(buf)
        lines=(tail+buf).split(b"\n")
        tail=lines.pop()
        yield from lines
        if i%(step*10)==0:
            print(name,"verified range",end+1,"of",size,flush=True)
    if tail:
        yield tail
    need(h.hexdigest()==digest,"official LFS digest mismatch")


def compress(name,gold):
    bkeys={q.encode(): {t.encode() for t in ts} for q,ts in gold.items()}
    counts=dict.fromkeys(bkeys,0)
    hits={k:{} for k in gold}
    prev={}
    seen=set()
    for line in stream(name):
        fields=line.split()
        need(len(fields)==6 and fields[1]==b"Q0" and fields[-1]==b"Faiss","unexpected TREC fields")
        q,_,t,n,s,_=fields
        need(q in bkeys, "unexpected query "+q.decode())
        rank=int(n)
        score=float(s)
        need(rank==counts[q]+1 and score<=prev.get(q,1e8), "non-monotone rank")
        counts[q]=rank
        prev[q]=score
        if rank<=100:
            need((q,t) not in seen,"duplicate top-100 result")
            seen.add((q,t))
            if t in bkeys[q]:
                hits[q.decode()][t.decode()]=rank
    need(len(counts)==6666 and min(counts.values())>=100,"not all test queries ranked")
    return {"source_sha256":FILES[name][2],"qrels_sha256":sha256((EV/"test.tsv").read_bytes()).hexdigest(),
            "num_rows":sum(counts.values()),"min_depth":min(counts.values()),
            "max_depth":max(counts.values()),"hits":hits}


def get(name,gold,fetch=False):
    out=CACHE/(name+".json")
    if not out.exists():
        if not fetch:
            raise FileNotFoundError("run fetch_rank.py --fetch")
        obj=compress(name,gold)
        CACHE.mkdir(exist_ok=True)
        out.write_bytes(json.dumps(obj,sort_keys=True,separators=(",",":"),ensure_ascii=False).encode())
    raw=out.read_bytes()
    obj=json.loads(raw)
    need(obj["source_sha256"]==FILES[name][2] and obj["qrels_sha256"]==sha256((EV/"test.tsv").read_bytes()).hexdigest(),"source drift")
    need(obj["hits"].keys()==gold.keys() and all(row.keys()<=gold[i] for i,row in obj["hits"].items()),"misaligned hits")
    print(name,len(obj["hits"]),obj["num_rows"],"cache sha256",sha256(raw).hexdigest(),flush=True)
    return obj["hits"]


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--fetch",action="store_true")
    args=ap.parse_args()
    gold=targets()
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(lambda n:get(n,gold,args.fetch), FILES))
