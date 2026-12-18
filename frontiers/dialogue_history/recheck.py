"""Post-development reuse of an untouched split. No training or model selection."""
import argparse,json
from collections import Counter,defaultdict
from hashlib import sha256
from io import BytesIO
from urllib.request import urlopen
from zipfile import ZipFile
import numpy as np
from source import load,CACHE,ARCHIVE,URL
from experiment import Index,Prefix,HOME
from windows_eval import location
from controls import order

MEMBER="multidoc2dial/multidoc2dial_dial_train.json"
NBYTES=36362816
DIGEST="c9a6ef2e0be22306429e0affa51c2ca164b2808a89a999e7756700170ed15d96"
NAMES="BWFL"
OFFSETS=dict(W=(0,-1,1),F=(0,1,2),L=(0,-1,-2))


def data(public):
    p=CACHE/"multidoc2dial_dial_train.json"
    if not p.exists() and public:
        with urlopen(URL,timeout=90) as fp:
            z=fp.read(ARCHIVE[0]+1)
        if (len(z),sha256(z).hexdigest())!=ARCHIVE:
            raise ValueError("unexpected archive")
        with ZipFile(BytesIO(z)) as archive:
            if archive.getinfo(MEMBER).file_size!=NBYTES:
                raise ValueError("unexpected member size")
            body=archive.read(MEMBER)
    else:
        body=p.read_bytes()
    if len(body)!=NBYTES or sha256(body).hexdigest()!=DIGEST:
        raise ValueError("unexpected dialogue file")
    if public and not p.exists():
        CACHE.mkdir(parents=True,exist_ok=True)
        p.write_bytes(body)
    return json.loads(body)


def norm(s):
    return " ".join(s.lower().split())


def utter(t):
    return t["role"],norm(t["utterance"])


def fingerprints(validation):
    vis=set()
    replies=set()
    for ds in validation["dial_data"].values():
        for d in ds:
            history=[]
            seen=False
            for t in d["turns"]:
                role,text=utter(t)
                if role=="agent":
                    if seen and history and history[-1][0]=="user" and t["references"]:
                        vis.add(tuple(history))
                        replies.add(text)
                    seen=True
                history.append((role,text))
    return vis,replies


def blank():
    return dict(n=0,methods={k:Counter() for k in NAMES},F_minus_W=Counter())


def one(summaries,lists,truth,words):
    cap=sum(words[x] for x in lists["B"])
    result={}
    for m,picks in lists.items():
        assert len(set(picks))==len(picks)==10
        shown=set()
        rem=cap
        for x in picks:
            if words[x]<=rem:
                rem-=words[x]
                shown.add(x)
        nwords=sum(words[x] for x in picks)
        hit=int(truth<=set(picks))
        kept=int(truth<=shown)
        result[m]=(hit,kept)
        for s in summaries:
            s["methods"][m].update(full=hit,any=int(bool(truth.intersection(picks))),words=nwords,
                                     capped_full=kept,capped_any=int(bool(truth&shown)),
                                     capped_words=cap-rem,capped_n=len(shown))
    d=result["F"][0]-result["W"][0]
    limited=result["F"][1]-result["W"][1]
    for s in summaries:
        s["n"]+=1
        s["F_minus_W"].update(gain=int(d>0),loss=int(d<0),delta=d,capped_delta=limited)
    return 1,d,limited


def bootstrap(perdlg):
    a=np.asarray(perdlg,dtype=np.int32)
    g=np.random.Generator(np.random.PCG64(20261216))
    totals=a.sum(axis=0)
    v=np.concatenate([a[g.integers(len(a),size=(50,len(a)))].sum(axis=1)
                      for _ in range(200)],axis=0)
    def effect(col):
        est=totals[col]*100/totals[0]
        low,high=np.quantile(v[:,col]*100/v[:,0],[.025,.975],method="linear")
        return [round(float(x),6) for x in (est,low,high)]
    return dict(clusters=len(a),seed=20261216,draws=len(v),fields=["estimate_pp","low95","high95"],
                F_minus_W=effect(1),capped_F_minus_W=effect(2))


def evaluate(src,docs,dev):
    seen_dev,resp_dev=fingerprints(dev)
    ix=Index(docs)
    loc,sz,words=location(docs)
    cohorts=defaultdict(blank)
    counts=Counter()
    ids=set()
    perdlg=[]
    hist=Counter()
    for domain,items in sorted(src["dial_data"].items()):
        for d in sorted(items,key=lambda x:x["dial_id"]):
            key=(domain,d["dial_id"])
            assert key not in ids
            ids.add(key)
            state=Prefix(ix)
            history=[]
            prev=set()
            earlier=False
            cluster=np.zeros(3,dtype=np.int64)
            for i,t in enumerate(d["turns"],1):
                who=t["role"]
                assert who in ("agent","user") and t["turn_id"]==i
                counts[who]+=1
                if who=="agent":
                    refs={(domain,r["doc_id"],r["id_sp"]) for r in t["references"]}
                    gold={loc[j] for j in refs}
                    curr={r[1] for r in refs}
                    if not gold:
                        counts["no_reference"]+=1
                    elif not history or history[-1][0]!="user":
                        counts["not_after_user"]+=1
                    elif not earlier:
                        counts["first_agent"]+=1
                    else:
                        # Same deterministic rank and center order as on validation.
                        top=np.argsort(-np.round(state.decayed,10),kind="stable")
                        seed=[loc[ix.keys[j]] for j in top[:20]]
                        lists={"B":seed[:10],**{m:order(seed,sz,o) for m,o in OFFSETS.items()}}
                        assert len(curr)==1
                        has_history=tuple(history) in seen_dev
                        has_response=norm(t["utterance"]) in resp_dev
                        counts.update(eligible=1,same_context=int(has_history),
                                      same_reply=int(has_response),
                                      context_or_reply=int(has_history or has_response))
                        hist[len(gold)]+=1
                        groups=["all","single" if len(gold)==1 else "multiple",
                                "domain_"+domain,"no_previous" if not prev else
                                "repeat_doc" if prev&curr else "changed_doc"]
                        if not (has_history or has_response):
                            groups.append("without_overlap")
                        cluster+=one([cohorts[k] for k in groups],lists,gold,words)
                    earlier=True
                    if curr:
                        prev=curr
                history.append(utter(t))
                state.observe(t["utterance"])
            if cluster[0]:
                perdlg.append(cluster)
        print("evaluated",domain,counts["eligible"],flush=True)
    counts["dialogues"]=len(ids)
    assert counts["agent"]==sum(counts[k] for k in ("eligible","first_agent","no_reference","not_after_user"))
    assert counts["eligible"]==cohorts["all"]["n"]==cohorts["without_overlap"]["n"]+counts["context_or_reply"]
    assert counts["eligible"]==sum(x[0] for x in perdlg)
    return dict(split="official train used for replication only, same dataset and document collection",
                train_sha256=DIGEST,protocol_sha256=sha256((HOME/"RECHECK.md").read_bytes()).hexdigest(),
                counts=counts,reference_histogram=hist,cohorts=cohorts,bootstrap=bootstrap(perdlg))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("need assertions")
    cli=argparse.ArgumentParser()
    cli.add_argument("--public",action="store_true")
    cli.add_argument("--write",action="store_true")
    opt=cli.parse_args()
    dev,docs=load(offline=not opt.public)
    out=evaluate(data(opt.public),docs,dev)
    raw=(json.dumps(out,sort_keys=True,indent=2)+"\n").encode()
    p=HOME/"recheck.json"
    if opt.write:
        p.write_bytes(raw)
    assert p.read_bytes()==raw,"replication changed"
    print("PASS",out["counts"],out["bootstrap"])
    for name,v in out["cohorts"].items():
        print(name,v["n"],{k:(d["full"],d["capped_full"]) for k,d in v["methods"].items()})
