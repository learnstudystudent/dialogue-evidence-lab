"""Post-hoc controls. Permute only within-document neighbors, not the index.

A and B denote the current / historical rankers from the original study.
First-reply results are disjoint from the main evaluation units but belong to
the same conversations. Never use current or future response text at inference.
"""
from collections import Counter
import json,random,argparse
import numpy as np
from experiment import HOME,Index,Prefix,load
from windows_eval import location
from windows import neighbors


def order(anchors,sizes,steps):
    selected=[]
    for d,p in anchors:
        for offset in steps:
            j=p+offset
            if 0<=j<sizes[d] and (d,j) not in selected:
                selected.append((d,j))
                if len(selected)==10:
                    return selected
    raise ValueError("bad anchor list")


class Perm:
    def __init__(self,sizes,seed):
        g=random.Random(seed)
        self.positions={}
        self.shuffled={}
        for d,n in sorted(sizes.items()):
            js=list(range(n))
            g.shuffle(js)
            self.positions[d]=[0]*n
            self.shuffled[d]=js
            for i,j in enumerate(js):
                self.positions[d][j]=i

    def window(self,anchors,sizes):
        mapped=[(d,self.positions[d][j]) for d,j in anchors]
        res=neighbors(mapped,sizes)
        return [(d,self.shuffled[d][j]) for d,j in res]


def init():
    return dict(n=0,full=Counter(),any=Counter(),words=Counter(),shuffle=[0]*20)


def run():
    src,docs=load(offline=True)
    ix=Index(docs)
    loc,sz,cost=location(docs)
    rand=[Perm(sz,20261216+seed) for seed in range(20)]
    panels={u:init() for u in ("all","first_agent","repeat_doc","changed_doc",
                                "single","multi_2_to_10")}
    for topic in sorted(src["dial_data"]):
        for dlg in sorted(src["dial_data"][topic],key=lambda v:v["dial_id"]):
            state=Prefix(ix)
            last=None
            prev=set()
            def options(scores):
                rank=np.argsort(-np.round(scores,10),kind="stable")
                return [loc[ix.keys[t]] for t in rank[:20]]
            for t in dlg["turns"]:
                who=t["role"]
                if who=="agent":
                    refs=t["references"]
                    curr={r["doc_id"] for r in refs}
                    assert curr
                    if last=="user":
                        # Chronological observations only.
                        a=options(state.latest)
                        b=options(state.decayed)
                        candidates={"A":a[:10],"A_window":neighbors(a,sz),"B":b[:10],
                                    "B_window":neighbors(b,sz),
                                    "backward":order(b,sz,(0,-1,-2)),
                                    "forward":order(b,sz,(0,1,2))}
                        gold={loc[topic,r["doc_id"],r["id_sp"]] for r in refs}
                        groups=(["all","repeat_doc" if prev&curr else "changed_doc",
                                 "single" if len(gold)==1 else "multi_2_to_10"] if prev else ["first_agent"])
                        for key in groups:
                            obj=panels[key]
                            obj["n"]+=1
                            for m,row in candidates.items():
                                assert len(set(row))==10
                                obj["full"][m]+=int(gold<=set(row))
                                obj["any"][m]+=int(bool(gold.intersection(row)))
                                obj["words"][m]+=sum(cost[x] for x in row)
                        for j,perm in enumerate(rand):
                            shuffled=perm.window(b,sz)
                            gain=int(gold<=set(shuffled))
                            for key in groups:
                                panels[key]["shuffle"][j]+=gain
                    prev=curr
                state.observe(t["utterance"])
                last=who
    ref=json.loads((HOME/"windows.json").read_bytes())["cohorts"]
    for name,v in panels.items():
        if name!="first_agent":
            assert v["n"]==ref[name]["n"]
            for k in ("full","any","words"):
                assert v[k]["B_window"]==ref[name]["methods"]["W"][k]
                assert v[k]["B"]==ref[name]["methods"]["B"][k]
        v["shuffle_min_mean_max"]=[min(v["shuffle"]),sum(v["shuffle"])/20,max(v["shuffle"])]
    return dict(scope="post-hoc descriptive, document-specific permutations fixed across turns",
                seeds=[20261216,20261235],panels=panels)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    opt=ap.parse_args()
    r=run()
    raw=(json.dumps(r,sort_keys=True,indent=2)+"\n").encode()
    p=HOME/"controls.json"
    if opt.write:
        p.write_bytes(raw)
    assert p.read_bytes()==raw
    for k,v in r["panels"].items():
        print(k,v["n"],v["full"],v["shuffle_min_mean_max"])
