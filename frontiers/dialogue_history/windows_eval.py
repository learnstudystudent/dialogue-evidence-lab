"""Replay the fixed top-ten expansion experiment. No per-turn outputs written."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import numpy as np
from experiment import Index,Prefix,HOME,WORDS,load
from windows import select

KEYS="BWPJD"
PAIRS=("D-B","W-B","P-B","J-B","D-W","D-P","D-J")


def location(docs):
    index={}
    size={}
    cost={}
    for domain,ds in docs["doc_data"].items():
        for doc,d in ds.items():
            spans=d["spans"]
            ordered=sorted(spans,key=lambda k:(int(spans[k]["start_sp"]),int(spans[k]["end_sp"]),k))
            size[domain,doc]=len(ordered)
            for i,x in enumerate(ordered):
                key=((domain,doc),i)
                index[domain,doc,x]=key
                cost[key]=len(WORDS.findall(spans[x]["text_sp"].lower()))
    return index,size,cost


def newstats():
    return dict(n=0,methods={m:Counter() for m in KEYS},diff={p:Counter() for p in PAIRS},
                exact_vs_greedy=Counter())


def summarize(stats,truth,choices,scores,cost):
    cap=sum(cost[i] for i in choices["B"])
    win={}
    for m,items in choices.items():
        left=cap
        selected=set()
        for x in items:
            if cost[x]<=left:
                selected.add(x)
                left-=cost[x]
        found=truth.intersection(items)
        hit=int(found==truth)
        matched=int(truth<=selected)
        win[m]=(hit,matched)
        words=sum(cost[x] for x in items)
        assert matched<=hit and (m!="B" or matched==hit)
        for v in stats:
            v["methods"][m].update(full=hit,any=int(bool(found)),words=words,
                                  capped_full=matched,capped_any=int(bool(truth&selected)),
                                  capped_words=cap-left,capped_n=len(selected))
    for v in stats:
        v["n"]+=1
        v["exact_vs_greedy"].update(better_objective=int(scores["D"]>scores["J"]),
               same_choices=int(set(choices["D"])==set(choices["J"])),
               different_hits=int(win["D"][0]!=win["J"][0]))
        for p in PAIRS:
            a,b=p.split("-")
            h,g=[u-vv for u,vv in zip(win[a],win[b])]
            v["diff"][p].update(gain=int(h>0),loss=int(h<0),delta=h,capped_delta=g)
    return [1,*[win[m][0] for m in KEYS],*[win[m][1] for m in KEYS]]


def resample(rows):
    z=np.asarray(rows,dtype=np.int32)
    rng=np.random.Generator(np.random.PCG64(20261216))
    s=z.sum(axis=0)
    v=np.concatenate([z[rng.integers(len(z),size=(100,len(z)))].sum(axis=1)
                      for _ in range(100)],axis=0)
    def diff(p,base):
        a,b=p.split("-")
        i,j=base+KEYS.index(a),base+KEYS.index(b)
        q=100*(v[:,i]-v[:,j])/v[:,0]
        low,high=np.quantile(q,[.025,.975],method="linear")
        return [round(float(x),6) for x in (100*(s[i]-s[j])/s[0],low,high)]
    return dict(seed=20261216,draws=len(v),clusters=len(z),fields=["estimate_pp","low95","high95"],
                full={p:diff(p,1) for p in PAIRS},capped={p:diff(p,6) for p in PAIRS})


def run():
    dialogs,docs=load(offline=True)
    ix=Index(docs)
    loc,size,cost=location(docs)
    cohorts={s:newstats() for s in ("all","single","multi_2_to_10","repeat_doc","changed_doc")}
    topics=Counter()
    clusters=[]
    for domain,items in sorted(dialogs["dial_data"].items()):
        for dlg in sorted(items,key=lambda d:d["dial_id"]):
            state=Prefix(ix)
            local=np.zeros(11,dtype=np.int32)
            prior=False
            prev=set()
            previous=None
            for t in dlg["turns"]:
                who=t["role"]
                if who=="agent":
                    annotations=t["references"]
                    dset={ref["doc_id"] for ref in annotations}
                    if annotations and previous=="user" and prior:
                        order=np.argsort(-np.round(state.decayed,10),kind="stable")
                        anchors=[loc[ix.keys[j]] for j in order[:20]]
                        choices,scores=select(anchors,size)
                        truth={loc[domain,r["doc_id"],r["id_sp"]] for r in annotations}
                        pos=[k[1] for k in truth]
                        assert 1<=len(truth)<=10 and len(dset)==1 and prev
                        group="single" if len(truth)==1 else "multi_2_to_10"
                        topic="repeat_doc" if dset&prev else "changed_doc"
                        if len(truth)>1:
                            topics.update(multiple=1,
                                    contiguous=int(len(pos)==max(pos)-min(pos)+1),
                                    within_three=int(max(pos)-min(pos)<3))
                        local+=summarize([cohorts[t] for t in ("all",group,topic)],truth,choices,scores,cost)
                    if annotations:
                        prev=dset
                    prior=True
                state.observe(t["utterance"])
                previous=who
            if local[0]>0:
                clusters.append(local)
    frozen=json.loads((HOME/"summary.json").read_bytes())["cohorts"]
    for key,v in cohorts.items():
        b=v["methods"]["B"]
        ref=frozen[key]["at"]["10"]["B"]
        assert v["n"]==frozen[key]["n"] and b["full"]==ref["all"] and b["any"]==ref["any"]
        for p in PAIRS:
            i,j=p.split("-")
            for metric,field in (("full","delta"),("capped_full","capped_delta")):
                assert v["methods"][i][metric]-v["methods"][j][metric]==v["diff"][p][field]
    return dict(protocol_sha256=sha256((HOME/"WINDOW_PROTOCOL.md").read_bytes()).hexdigest(),
                geometry=topics,cohorts=cohorts,paired_bootstrap=resample(clusters))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    cli=argparse.ArgumentParser()
    cli.add_argument("--write",action="store_true")
    args=cli.parse_args()
    r=run()
    p=HOME/"windows.json"
    raw=(json.dumps(r,sort_keys=True,indent=2)+"\n").encode()
    if args.write:
        p.write_bytes(raw)
    assert p.read_bytes()==raw
    print("PASS",r["geometry"],r["paired_bootstrap"]["full"])
    for name,d in r["cohorts"].items():
        print(name,d["n"],{m:(x["full"],x["capped_full"],x["any"],round(x["words"]/d["n"],1))
              for m,x in d["methods"].items()})
