"""Offline retrieval by dialogue prefix, with no answer or annotation as input."""
import argparse
from collections import Counter,defaultdict
from hashlib import sha256
import json,math,re
from pathlib import Path
import numpy as np

from guard import merge
from source import load

HOME=Path(__file__).resolve().parent
METHODS=("A","B","H","R","G")
CUTOFFS=(1,5,10,20,50)
WORDS=re.compile("[a-z0-9]+")
SPLITS=("all","repeat_doc","changed_doc","no_previous","multi_2_to_10","over_10","single")


class Index:
    def __init__(self,docs):
        content={}
        for domain,unit in docs["doc_data"].items():
            for docid,doc in unit.items():
                assert docid==doc["doc_id"]
                for key,span in doc["spans"].items():
                    assert span["id_sp"]==key
                    content[(domain,docid,key)]=doc["title"]+" "+span["text_sp"]
        self.keys=sorted(content)
        self.ids={name:i for i,name in enumerate(self.keys)}
        self.n=len(content)
        lengths=[]
        postings=defaultdict(list)
        for i,key in enumerate(self.keys):
            v=Counter(WORDS.findall(content[key].lower()))
            lengths.append(sum(v.values()))
            for word,tf in v.items():
                postings[word].append((i,tf))
        ln=np.array(lengths,dtype=np.float64)
        norm=1.2*(.25+.75*ln/ln.mean())
        self.inv={}
        for token,post in postings.items():
            df=len(post)
            ids,tf=np.asarray(post,dtype=np.int32).T
            idf=math.log(1+(self.n-df+.5)/(df+.5))
            self.inv[token]=(ids,idf*(tf*2.2)/(tf+norm[ids]))
        self.stats=dict(candidates=self.n,terms=len(postings),tokens=sum(lengths))

    def score(self,text):
        scores=np.zeros(self.n,dtype=np.float64)
        for token in sorted(set(WORDS.findall(text.lower()))):
            if token in self.inv:
                ids,values=self.inv[token]
                scores[ids]+=values
        return scores


class Prefix:
    """The predictor only receives completed utterances in chronological order."""
    def __init__(self,index):
        self.index=index
        self.latest=self.decayed=self.uniform=None

    def observe(self,text):
        v=self.index.score(text)
        if self.latest is None:
            self.decayed=v.copy()
            self.uniform=v.copy()
        else:
            self.decayed*=.5
            self.decayed+=v
            self.uniform+=v
        self.latest=v

    def rankings(self):
        def order(v):
            return np.argsort(-np.round(v,10),kind="stable")
        a,b,h=[order(x) for x in (self.latest,self.decayed,self.uniform)]
        n=len(a)
        pos=np.arange(1,n+1,dtype=np.int32)
        ra=np.empty(n,dtype=np.int32)
        rb=np.empty_like(ra)
        ra[a]=pos
        rb[b]=pos
        r=order(1.0/(60+ra)+1.0/(60+rb))
        end=max(CUTOFFS)
        g,depth=merge(a[:end].tolist(),b[:end].tolist())
        assert len(g)>=end
        for k in CUTOFFS:
            d=depth[k]
            assert d>=k//2 and d<=k
            assert set(a[:d])|set(b[:d])<=set(g[:k])
            assert d==k or len(set(a[:d+1])|set(b[:d+1]))>k
        return dict(A=a[:end],B=b[:end],H=h[:end],R=r[:end],G=g[:end]),depth


def point(stats,ranking,truth,depth):
    order={m:{int(t):i for i,t in enumerate(z,1)} for m,z in ranking.items()}
    lo={m:min(ix.get(t,999) for t in truth) for m,ix in order.items()}
    hi={m:max(ix.get(t,999) for t in truth) for m,ix in order.items()}
    for v in stats:
        v["n"]+=1
        v["ref_count"]+=len(truth)
        v["depth_hist"][depth[10]]+=1
        for k in CUTOFFS:
            row=v["at"][k]
            for m in METHODS:
                row[m]["all"]+=int(hi[m]<=k)
                row[m]["any"]+=int(lo[m]<=k)
                row[m]["gain_vs_A"]+=int(hi[m]<=k<hi["A"])
                row[m]["loss_vs_A"]+=int(hi["A"]<=k<hi[m])
            row["oracle"]["all"]+=int(min(hi["A"],hi["B"])<=k)
            row["oracle"]["any"]+=int(min(lo["A"],lo["B"])<=k)
    for k in CUTOFFS:
        if min(hi["A"],hi["B"])<=depth[k]:
            assert hi["G"]<=k
    return np.array([1,*[int(hi[m]<=10) for m in METHODS]],dtype=np.int32)


def init():
    return dict(n=0,ref_count=0,depth_hist=Counter(),
                at={k:{m:Counter() for m in METHODS+("oracle",)} for k in CUTOFFS})


def bootstrap(counts):
    counts=np.asarray(counts,dtype=np.int32)
    rng=np.random.Generator(np.random.PCG64(20261216))
    total=counts.sum(axis=0)
    vals=[]
    for _ in range(100):
        idx=rng.integers(len(counts),size=(100,len(counts)))
        draws=counts[idx].sum(axis=1)
        assert np.all(draws[:,0]>0)
        vals.extend(100*(draws[:,2]-draws[:,1])/draws[:,0])
    limits=np.quantile(vals,[.025,.975],method="linear")
    return dict(seed=20261216,draws=len(vals),clusters=len(counts),
                effect_pp=round(float(100*(total[2]-total[1])/total[0]),6),
                ci95_pp=[round(float(t),6) for t in limits])


def compute():
    dialogs,docs=load(offline=True)
    index=Index(docs)
    summary={s:init() for s in SPLITS}
    domains={}
    counts=Counter()
    reason=Counter()
    lengths=Counter()
    clusters=[]
    all_ids=set()
    for domain,items in sorted(dialogs["dial_data"].items()):
        domains[domain]=init()
        for dlg in sorted(items,key=lambda d:d["dial_id"]):
            key=(domain,dlg["dial_id"])
            assert key not in all_ids
            all_ids.add(key)
            counts["dialogs"]+=1
            state=Prefix(index)
            earlier=False
            prev=set()
            last=None
            local=np.zeros(6,dtype=np.int32)
            for i,t in enumerate(dlg["turns"],1):
                who=t["role"]
                assert i==t["turn_id"] and who in ("user","agent")
                counts[who]+=1
                if who=="agent":
                    refs={(domain,r["doc_id"],r["id_sp"]) for r in t["references"]}
                    ids={index.ids[r] for r in refs}
                    docids={r[1] for r in refs}
                    if not ids:
                        reason["no_reference"]+=1
                    elif last!="user":
                        reason["not_after_user"]+=1
                    elif not earlier:
                        reason["first_agent"]+=1
                    else:
                        # Only state.observe() from previous turns can affect the ranking.
                        lists,depth=state.rankings()
                        band=("no_previous" if not prev else
                              "repeat_doc" if docids&prev else "changed_doc")
                        size="single" if len(ids)==1 else "multi_2_to_10" if len(ids)<=10 else "over_10"
                        lengths[len(ids)]+=1
                        local+=point([summary["all"],summary[band],summary[size],domains[domain]],lists,ids,depth)
                    earlier=True
                    if docids:
                        prev=docids
                # The target agent utterance is added only AFTER that turn is scored.
                state.observe(t["utterance"])
                last=who
            if local[0]:
                clusters.append(local)
    counts["eligible"]=sum(lengths.values())
    counts["excluded"]=sum(reason.values())
    assert counts["eligible"]+counts["excluded"]==counts["agent"]
    assert sum(v["n"] for v in domains.values())==counts["eligible"]
    assert sum(summary[k]["n"] for k in SPLITS[1:4])==counts["eligible"]
    assert sum(summary[k]["n"] for k in SPLITS[4:])==counts["eligible"]
    for s,v in {**summary,**domains}.items():
        for k,row in v["at"].items():
            for m in METHODS:
                assert row[m]["all"]<=row[m]["any"]<=v["n"]
                assert row[m]["gain_vs_A"]-row[m]["loss_vs_A"]==row[m]["all"]-row["A"]["all"]
        assert sum(v["depth_hist"].values())==v["n"]
    return dict(protocol_sha256=sha256((HOME/"PROTOCOL.md").read_bytes()).hexdigest(),
                candidates=index.stats,counts=counts,exclusive_exclusions=reason,reference_histogram=lengths,
                primary_bootstrap=bootstrap(clusters),cohorts=summary,domains=domains)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    r=compute()
    raw=(json.dumps(r,sort_keys=True,indent=2)+"\n").encode()
    p=HOME/"summary.json"
    if args.write:
        p.write_bytes(raw)
    if p.read_bytes()!=raw:
        raise ValueError("Dialogue results differ")
    print("PASS",r["counts"],r["exclusive_exclusions"],r["primary_bootstrap"])
    for k,v in r["cohorts"].items():
        print(k,v["n"],"all @10",{m:y["all"] for m,y in v["at"][10].items()})
