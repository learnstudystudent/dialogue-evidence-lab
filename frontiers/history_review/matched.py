"""Adversarial word-budget check. Keep W untouched. Clip only F to W's cost.

Both rankings are regenerated with the independent lexical implementation.
Exercise the public selection function on the same positions for every turn.
"""
from collections import Counter
import argparse,json,sys
from pathlib import Path
import numpy as np
from direction import Index,load,ordered_links,ranked_centers,expand,OFFSETS,HERE,TRAIN,TRAIN_SHA256,sha256
sys.path.insert(0,str(HERE.parent/"dialogue_history"))
from expand import extend,STEPS


def compare(chats,index,ids,local,words,reference):
    pos={i:(doc[0],j) for i,(doc,j) in local.items()}
    sizes={doc[0]:len(doc) for doc,j in local.values()}
    lookup={v:k for k,v in pos.items()}
    assert len(pos)==len(lookup)
    stats={k:Counter() for k in ("all","multi","single")}
    clusters=[]
    for domain,ds in chats["dial_data"].items():
        for d in ds:
            seen=False
            previous=None
            u=np.zeros(index.n)
            n=delta=0
            for t in d["turns"]:
                if t["role"]=="agent":
                    if previous=="user" and seen and t["references"]:
                        c=ranked_centers(u)
                        a,z=[expand(c,OFFSETS[m],local) for m in ("W","F")]
                        for tag,expected in (("symmetric",a),("forward",z)):
                            row=extend([pos[i] for i in c],sizes,10,STEPS[tag])
                            assert expected==[lookup[x] for x in row]
                        cap=sum(words[i] for i in a)
                        left=cap
                        clipped=set()
                        for i in z:
                            if words[i]<=left:
                                clipped.add(i)
                                left-=words[i]
                        target={ids[domain,v["doc_id"],v["id_sp"]] for v in t["references"]}
                        w=int(target<=set(a))
                        f=int(target<=set(z))
                        limited=int(target<=clipped)
                        assert limited<=f and left>=0
                        for k in ("all","single" if len(target)==1 else "multi"):
                            stats[k].update(n=1,W=w,F=f,limited_F=limited,gain=int(limited>w),
                                       loss=int(limited<w),delta=limited-w,W_words=cap,
                                       limited_words=cap-left,F_words=sum(words[x] for x in z),
                                       reduced=int(len(clipped)<10))
                        n+=1
                        delta+=limited-w
                    seen=True
                previous=t["role"]
                u*=.5
                u+=index.score(t["utterance"])
            if n:
                clusters.append((n,delta))
    for key in ("W","F"):
        assert stats["all"][key]==reference["main"]["ten_spans"][key]
    assert stats["all"]["n"]==reference["main"]["turns"]
    rng=np.random.Generator(np.random.PCG64(20261216))
    v=np.array(clusters,dtype=np.int32)
    sample=np.concatenate([v[rng.integers(len(v),size=(50,len(v)))].sum(axis=1)
                           for _ in range(200)],axis=0)
    ci=np.quantile(sample[:,1]*100/sample[:,0],[.025,.975],method="linear")
    return dict(groups=stats,draws=10000,clusters=len(v),seed=20261216,
                estimate_pp=round(100*stats["all"]["delta"]/stats["all"]["n"],6),
                ci95_pp=[round(float(t),6) for t in ci])


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("need assertions")
    cli=argparse.ArgumentParser()
    cli.add_argument("--write",action="store_true")
    opt=cli.parse_args()
    raw=TRAIN.read_bytes()
    assert sha256(raw).hexdigest()==TRAIN_SHA256
    dev,docs=load(offline=True)
    ix=Index(docs["doc_data"])
    mapping=ordered_links(ix,docs["doc_data"])
    ref=json.loads((HERE/"direction.json").read_bytes())
    stats={}
    for name,data in (("validation",dev),("train",json.loads(raw))):
        block=stats[name]=compare(data,ix,*mapping,ref[name])
        print(name,block["groups"]["all"],block["estimate_pp"],block["ci95_pp"],flush=True)
    p=HERE/"matched.json"
    blob=(json.dumps(stats,sort_keys=True,indent=2)+"\n").encode()
    if opt.write:
        p.write_bytes(blob)
    assert p.read_bytes()==blob
