"""Build local numerical tables. Per-turn data are never part of the release."""
import argparse
import gc
import hashlib
import json
from time import perf_counter
from pathlib import Path
import numpy as np
from retrieve import HERE, CACHE, Index, SEED, BASE, data, md2d_entries, iter_prefixes


def ground(domain,turns,decisions,index):
    prev = None
    seen = False
    for i,t in enumerate(turns):
        assert t["turn_id"] == i+1
        if t["role"] == "user":
            continue
        assert t["role"] == "agent"
        gold = {index.ids[domain,r["doc_id"],r["id_sp"]] for r in t["references"]}
        docs = {int(index.doc[k]) for k in gold}
        if seen and i-1 in decisions and gold:
            pred = decisions[i-1]
            ids, pairs = pred["ids"],pred["rows"]
            left,right = pairs.T
            member = np.array([int(int(x) in gold) for x in ids],dtype=np.int32)
            cs = np.r_[0,np.cumsum(member)]
            labels = ((right-left+1==len(gold)) & (cs[right+1]-cs[left]==len(gold)))
            assert labels.sum() <= 1
            overlap = -1 if prev is None else int(bool(prev & docs))
            valid = int(member.sum()==len(gold))
            words = sum(int(index.words[k]) for k in gold)
            # Each distinct document set gets its own deterministic cluster.
            docgroup = tuple(sorted(docs))
            yield pred,labels,member,overlap,docgroup,gold,valid,words
        if docs:
            prev = docs
        seen = True


def build(split, index,domain_names,download=False):
    training = split=="train"
    talks = data("dial_"+split,download)["dial_data"]
    assert set(talks)==set(domain_names)
    print(split, "begin",flush=True)
    started = perf_counter()
    total = np.zeros(2*len(BASE),dtype=int)
    n = 0
    chatid = 0
    seen_docs = {}
    for fold,domain in enumerate(domain_names):
        rng = np.random.default_rng(SEED+fold)
        sb,si,yb,yi,xx,hh,cc,grid,meta = [],[],[],[],[],[],[],[],[]
        for chat in talks[domain]:
            chatid += 1
            turns = chat["turns"]
            stream = ((t["role"]=="user",t["utterance"]) for t in turns)
            decisions = dict(iter_prefixes(index,stream))
            for pred,labels,member,overlap,docgroup,gold,valid,words in ground(domain,turns,decisions,index):
                n += 1
                x = pred["x"]
                single = pred["rows"][:,0]==pred["rows"][:,1]
                assert single.sum()==len(member)
                hits = np.asarray([int(gold.issubset(r)) for r in pred["selected"]])
                total += hits
                if training:
                    keep = labels | (rng.random(len(labels))<0.125)
                    sb.append(x[keep])
                    yb.append(labels[keep])
                    keepi = (member>0) | (rng.random(len(member))<0.25)
                    si.append(x[single][keepi])
                    yi.append(member[keepi]>0)
                else:
                    cluster = seen_docs.setdefault(docgroup,len(seen_docs))
                    grid.append(np.column_stack((pred["run"],index.words[pred["ids"]],member)))
                    xx.append(x)
                    hh.append(hits)
                    costs = [sum(int(index.words[i]) for i in r) for r in pred["selected"]]
                    assert max(costs[len(BASE):]) <= pred["cap"]
                    cc.append(costs)
                    meta.append([chatid,cluster,overlap,len(gold),valid,words,pred["cap"],len(member),
                                 int(labels.sum()),len(docgroup)])
        filename = CACHE/f"{split}_{fold}.npz"
        if training:
            np.savez(filename,gx=np.concatenate(sb),gy=np.concatenate(yb),
                     ix=np.concatenate(si),iy=np.concatenate(yi))
        else:
            np.savez(filename,x=np.concatenate(xx),grid=np.concatenate(grid),base=np.asarray(hh),
                     costs=np.asarray(cc),meta=np.asarray(meta))
        del sb,si,yb,yi,xx,grid,decisions
        gc.collect()
        print(domain,n,"queries,",round(filename.stat().st_size/1e6,1),"MB,",
              round(perf_counter()-started,1),"s",flush=True)
    if training:
        assert n==19332 and list(total[:4])==[1806,4309,5111,2485]
    else:
        assert n==3766 and list(total[:4])==[310,810,963,458]
    print(split, "pre-existing baseline hashes confirmed",total.tolist(),flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--download",action="store_true")
    p.add_argument("--split",choices=["train","validation","all"],default="all")
    args = p.parse_args()
    if not __debug__:
        raise RuntimeError("run with assertions")
    assert hashlib.sha256((HERE/"PROTOCOL.md").read_bytes()).hexdigest()=="2cfdcb21e9903266edfbfece97f26c23561d5915fd444b52634ea1b7ce0fa15a"
    CACHE.mkdir(exist_ok=True)
    dom = data("doc",args.download)["doc_data"]
    names = sorted(dom)
    index = Index(md2d_entries(dom))
    assert len(names)==4 and index.n==35659
    (CACHE/"domains.json").write_text(json.dumps(names),encoding="utf8")
    for split in ("validation","train"):
        if args.split in {split,"all"}:
            build(split,index,names,args.download)


if __name__=="__main__":
    main()
