"""Private lotteries and pure minimax choices on the frozen reader inputs."""
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import sys
from time import perf_counter
import os

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
CACHE=HERE/".cache"
sys.path[:0]=[str(ROOT/x) for x in ("reader","mixed","robust_review","reader_audit")]
from reader_core import CACHE as OLD, TAGS, NAMES, sha, encode
from lock import verify
import compare as original

SEAL=HERE/"lock.json"
NAMES_LOCK=("PROTOCOL.md","pick.py","apply.py","statistics_qa.py")


def record():
    files=[HERE/s for s in NAMES_LOCK]+[ROOT/"reader/results.json",ROOT/"reader/lock.json",
        ROOT/"mixed/randomize.py",ROOT/"robust/endpoints.py",ROOT/"robust_review/disjoint.py",
        ROOT/"reader_audit/audit_logits.py"]
    return {p.relative_to(ROOT).as_posix():sha256(p.read_bytes().replace(b"\r\n",b"\n")).hexdigest() for p in files}


def lock(initial=False):
    contents=record()
    if initial:
        assert not SEAL.exists() and not CACHE.exists()
        with SEAL.open('xb') as f:
            f.write((json.dumps(contents,indent=2)+"\n").encode())
    assert contents==json.loads(SEAL.read_bytes())
    old=json.loads((ROOT/"reader/results.json").read_bytes())
    assert verify()==old["lock_sha256"]
    return sha256(SEAL.read_bytes().replace(b"\r\n",b"\n")).hexdigest(),old


def solve(corpus,new,model):
    import numpy as np
    from randomize import Endpoints,validated,_pack,objective,solve_mixed
    from disjoint import minimize
    ids,run=new["ids"],new["run"]
    w=np.zeros((len(ids),3),dtype=np.int64)
    w[run[:,None]>np.arange(3)]=model.score(new["x"])
    gap=np.r_[run[1:]==1,True]
    assert np.array_equal(gap[:-1],np.array([i+1!=j or corpus.index.doc[i]!=corpus.index.doc[j]
                   for i,j in zip(ids,ids[1:])]))
    costs=corpus.index.words[ids]
    cap=int(new["cap"])
    _,c,k,b=validated(w,costs,10,cap)
    x,_=_pack(w,c,k,b)
    def ids_of(mask):
        assert mask.sum()<=10 and int(costs[mask].sum())<=cap
        return sorted(map(int,ids[mask]))
    base=ids_of(x)
    if not w.any():
        return [base,base,[["1",base]]],[0,0,0,"0",0],[],[]
    law=Endpoints.from_joint(w,gap)
    top=law.regret(x,costs,10,cap)
    v,z,nodes=minimize(law.base,law.delta,costs,10,cap)
    assert v==law.regret(z,costs,10,cap).regret<=top.regret
    mix=solve_mixed(law,costs,10,cap,max_rounds=None)
    assert mix.closed and mix.upper<=v and mix.upper==mix.lower
    proof=law.witness(mix.rival)
    assert objective(proof,mix.rival)==_pack(proof,c,k,b)[1]
    assert sum(a*(objective(proof,mix.rival)-objective(proof,q)) for a,q in mix.selection)==mix.upper
    def dist(rows):
        assert sum(a for a,u in rows)==1 and min(a for a,u in rows)>0
        return [[str(a),ids_of(u)] for a,u in rows]
    return [base,ids_of(z),dist(mix.selection)],[law.total,int(top.regret),int(v),str(mix.upper),mix.rounds],dist(mix.opponent),ids_of(mix.rival)


def select(tag):
    from threadpoolctl import threadpool_limits
    import run_transfer as rt
    seal,report=lock()
    start=perf_counter()
    CACHE.mkdir(exist_ok=True)
    source=OLD/f"{tag}.picks.jsonl"
    assert report["selection"][tag]["sha256"]==sha(source)
    pretrained=rt.Ensemble(rt.TREES/"fusion_g.npz")
    corpus,items,p,v,keys,sig=rt.prepare(tag,False,"cuda")
    assert sig==json.loads((ROOT/f"fusion_transfer/{tag}.json").read_bytes())["embeddings"]
    check=iter(original.lines(source))
    output=CACHE/f"{tag}.actions.jsonl"
    temp=output.with_suffix(".part")
    n=max_support=max_iter=0
    with threadpool_limits(limits=2,user_api="blas"),temp.open("wb") as stream:
        for d,(_,qs,past,_) in enumerate(items):
            for t,(_,new,_,_) in rt.visible(tag,corpus,qs,past,keys,v,p):
                a,b,masks=next(check)
                assert (a,b)==(d,t)
                actions,info,opp,rival=solve(corpus,new,pretrained)
                assert actions[0]==masks[NAMES.index("X.D")]
                max_support=max(max_support,len(actions[2]))
                max_iter=max(max_iter,info[-1])
                stream.write(encode([d,t,actions,info,opp,rival]))
                n+=1
                if n%250==0:
                    print(tag,n,"max support/steps",max_support,max_iter,round(perf_counter()-start,1),flush=True)
    assert next(check,None) is None and n==report["selection"][tag]["nonfirst"]
    os.replace(temp,output)
    out=dict(lock=seal,count=n,action_hash=sha(output),largest_support=max_support,most_rounds=max_iter)
    (CACHE/f"{tag}.picks.json").write_bytes(encode(out))
    print("PASS",tag,out,flush=True)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    if sys.argv[1:]==["--lock"]:
        print(lock(True)[0])
    else:
        assert len(sys.argv)==2 and sys.argv[1] in TAGS
        select(sys.argv[1])
