"""Read-only CPU certificate replay for every risk strategy, using cached vectors.

Retains the frozen candidate features and learned integer scores. Independently
rebuilds FIFO couplings and exact best-response values without importing the
endpoint solver, disjoint optimizer or random strategy construction.
"""
from __future__ import annotations
from collections import Counter,deque
from fractions import Fraction as Q
from hashlib import sha256
from math import lcm
from pathlib import Path
import argparse
import json
import os
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import verify_risk as audit
from verify_risk import io,ROOT,CACHE,RISK
os.environ["NUMBA_NUM_THREADS"]="2"
os.environ["CUDA_VISIBLE_DEVICES"]=""
import numpy as np
from numba import njit
from threadpoolctl import threadpool_limits


@njit
def fast(table,bonus,cost,cap,k):
    """Suffix value with preceding run length 0, exactly 1, or at least 2.

    The singleton reward is paid on closing a length-one run, including at EOF.
    Each cell is an at-most budget. No traceback or tie rule is needed for values.
    """
    n = len(cost)
    rows = np.zeros((3,k+1,cap+1),dtype=np.int64)
    old = np.empty_like(rows)
    rows[1,:,:] = bonus[n-1]
    for i in range(n-1,-1,-1):
        charge = cost[i]
        one,pair,triple = table[i]
        previous = bonus[i-1] if i else 0
        for slots in range(k+1):
            for b in range(cap+1):
                skip = rows[0,slots,b]
                p,q,r = skip,skip+previous,skip
                if b>=charge and slots:
                    z = rows[2,slots-1,b-charge]+one+pair
                    p = max(p,rows[1,slots-1,b-charge]+one)
                    q,r = max(q,z),max(r,z+triple)
                old[0,slots,b],old[1,slots,b],old[2,slots,b] = p,q,r
        old,rows = rows,old
    return rows[0,k,cap]


def value(table,bonus,cost,cap,k=10):
    """Use arbitrary-precision object cells when clearing rational denominators overflows."""
    den = lcm(*(v.denominator for v in bonus))
    charge = np.asarray(cost,dtype=np.int64)
    cap = min(cap,sum(sorted(map(int,cost),reverse=True)[:k]))
    weights = [int(v*den) for v in bonus]
    total = sum(sum(row) for row in table)*den+sum(weights)
    if total<2**62:
        a = np.array(table,dtype=np.int64)*den
        b = np.array(weights,dtype=np.int64)
        return Q(int(fast(a,b,charge,cap,k)),den)
    matrix = np.zeros((3,k+1,cap+1),dtype=object)
    matrix[1,:,:] = weights[-1]
    for i in reversed(range(len(table))):
        out = np.stack([matrix[0],matrix[0]+(weights[i-1] if i else 0),matrix[0]])
        fee = int(cost[i])
        if fee<=cap:
            for j in (0,1,2):
                take = matrix[min(j+1,2),:-1,:cap+1-fee]+sum(table[i][:j+1])*den
                out[j,1:,fee:] = np.maximum(out[j,1:,fee:],take)
        matrix = out
    return Q(matrix[0,k,cap],den)


def canonical(w,gaps):
    """Match outstanding start mass to successive ends in queue order."""
    n = len(w)
    s,e = [0]*n,[0]*n
    for right,row in enumerate(w):
        for offset,v in enumerate(row):
            if v:
                assert right>=offset and v>0 and not any(gaps[right-offset:right])
                s[right-offset]+=v
                e[right]+=v
    table = [[0,0,0] for _ in range(n)]
    queue = deque()
    for j,(supply,demand) in enumerate(zip(s,e)):
        if supply:
            queue.append([j,supply])
        while demand:
            i,b = queue[0]
            assert j-i<=2
            take = min(b,demand)
            table[j][j-i] += take
            demand -= take
            queue[0][1]-=take
            if not queue[0][1]:
                queue.popleft()
        assert not gaps[j] or not queue
    assert not queue
    delta = [min(table[j][1],table[j+1][1]) if j+1<n else 0 for j in range(n)]
    return table,delta


def isolated(u):
    return {i for i in u if i-1 not in u and i+1 not in u}


def mass(table,u):
    return sum(table[i][0]+(table[i][1] if i-1 in u else 0)+
               (table[i][2] if i-1 in u and i-2 in u else 0) for i in u)


def check_game(w,fees,gaps,cap,actions,info,opponent,rival):
    joint,pure,mixed = actions
    total,raw,fixed,mix,steps = info
    assert total==sum(sum(r) for r in w)
    all_masks = [joint,pure,rival]+[x for p,x in mixed+opponent]
    for x in all_masks:
        assert len(x)==len(set(x))<=10 and sum(fees[i] for i in x)<=cap
    if not total:
        assert not raw and not fixed and not Q(mix) and joint==pure
        assert mixed==[["1",joint]] and not opponent and not rival and not steps
        return dict(turns=1,zero_mass=1)
    audit.probability(mixed)
    audit.probability(opponent)
    base,delta = canonical(w,gaps)
    target = Q(mix)
    n = len(fees)
    assert value(w,[0]*n,fees,cap)==mass(w,set(joint))
    memo = {}
    def maximum(coeff):
        key = tuple(coeff)
        if key not in memo:
            memo[key] = value(base,coeff,fees,cap)
        return memo[key]
    for u,r in ((joint,raw),(pure,fixed)):
        iso = isolated(set(u))
        bonus = [d if i not in iso else 0 for i,d in enumerate(delta)]
        assert maximum(bonus)-mass(base,set(u))==r
    def averages(rows):
        base_mass = Q(0)
        probs = [Q(0)]*n
        for q,u in rows:
            base_mass += Q(q)*mass(base,set(u))
            for i in isolated(set(u)):
                probs[i] += Q(q)
        return base_mass,probs
    b,p = averages(mixed)
    a,q = averages(opponent)
    plus = [d*(1-x) for d,x in zip(delta,p)]
    minus = [d*x for d,x in zip(delta,q)]
    upper = maximum(plus)-b
    lower = a+sum(minus)-maximum(minus)
    assert lower==upper==target and target<=fixed<=raw
    for y in [rival]+[u for _,u in opponent]:
        assert mass(base,set(y))+sum(plus[i] for i in isolated(set(y)))-b==target
    for _,x in mixed:
        assert a+sum(minus)-mass(base,set(x))-sum(minus[i] for i in isolated(set(x)))==target
    return dict(turns=1,nonzero_mass=1,checked_exact_bounds=1,checked_joint_optimality=1,
                checked_pure_regret=1,certified_by_integer_rounding=int(fixed-1<lower),
                positive_mixed_risk=int(target>0),nontrivial_support=int(len(mixed)>1),
                defender_masks=len(mixed),opponent_masks=len(opponent),value_programs=len(memo)+1)


def matrices(tag,rt):
    docs,heads,items = rt.source.read(tag)
    corpus = rt.source.Corpus(docs,heads)
    table = {}
    for _,qs,answers,_ in items:
        for i,question in enumerate(qs):
            if i:
                table.setdefault(answers[i-1],len(table))
            table.setdefault(question,len(table))
    texts = [((head+" ") if head else "")+body[a:b] for i,(body,head) in
             enumerate(zip(docs,heads)) for a,b in corpus.bounds[i]]
    target = json.loads((ROOT/"fusion_transfer"/f"{tag}.json").read_bytes())["embeddings"]
    def matrix(key,words):
        prefix = ROOT/"fusion_transfer"/".cache"/f"{tag}_{key}"
        info = json.loads(prefix.with_suffix(".json").read_bytes())
        h = sha256()
        for text in words:
            encoded = text.encode()
            h.update(len(encoded).to_bytes(8,"little"))
            h.update(encoded)
        assert h.hexdigest()==info["signature"]["input_sha256"]
        x = np.load(prefix.with_suffix(".npy"),allow_pickle=False)
        assert sha256(x.tobytes()).hexdigest()==target[key]["hash"]==info["vector_sha256"]
        assert x.shape==(len(words),384) and x.dtype==np.float32
        return x.astype(np.float64)
    return corpus,items,table,matrix("p",texts),matrix("q",table)


def regenerate(tag,report,rt,tree):
    corpus,items,table,p,v = matrices(tag,rt)
    result = Counter()
    with (CACHE/f"{tag}.actions.jsonl").open("rb") as file,(io.CACHE/f"{tag}.picks.jsonl").open("rb") as orig:
        for d,(_,questions,past,_) in enumerate(items):
            for t,(_,new,_,f) in rt.visible(tag,corpus,questions,past,table,v,p):
                i,j,actions,info,opp,rival = json.loads(next(file))
                a,b,masks = json.loads(next(orig))
                assert (i,j)==(a,b)==(d,t)
                assert actions[0]==masks[1] and sorted(map(int,f))==masks[3]
                ids = list(map(int,new["ids"]))
                loc = {x:m for m,x in enumerate(ids)}
                assert len(loc)==len(ids)
                gaps = [y!=x+1 or corpus.index.doc[x]!=corpus.index.doc[y] for x,y in zip(ids,ids[1:])]+[True]
                fees = [int(corpus.index.words[x]) for x in ids]
                cap = int(new["cap"])
                assert cap==sum(int(corpus.index.words[z]) for z in f)
                weights = [[0,0,0] for _ in ids]
                values = tree.score(new["x"])
                used = set()
                for (l,r),s in zip(new["rows"],values,strict=True):
                    l,r = int(l),int(r)
                    assert 0<=r-l<=2 and not any(gaps[l:r]) and (l,r) not in used
                    weights[r][r-l] = int(s)
                    used.add((l,r))
                assert len(used)==sum(1 for x in range(len(ids)) for y in range(max(0,x-2),x+1)
                                      if not any(gaps[y:x]))
                def remap(xs):
                    return [loc[x] for x in xs]
                def remap_dist(rows):
                    return [[z,remap(mask)] for z,mask in rows]
                converted = [remap(actions[0]),remap(actions[1]),remap_dist(actions[2])]
                result.update(check_game(weights,fees,gaps,cap,converted,info,remap_dist(opp),remap(rival)))
                if result["turns"]%1000==0:
                    print(tag,result["turns"],flush=True)
        assert next(file,None) is None and next(orig,None) is None
    assert result["turns"]==report["metadata"][tag]["count"]
    corpus.lookup.cache_clear()
    return dict(result)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    report,old = audit.completed()
    treefile = ROOT/"use/.cache/fusion_g.npz"
    for target in [treefile]+[ROOT/"fusion_transfer/.cache"/f"{tag}_{k}.{ext}"
                             for tag in io.TAGS for k in ("p","q") for ext in ("json","npy")]:
        if not target.is_file():
            raise FileNotFoundError("Offline input missing. No download or training will be started.")
    sys.path.insert(0,str(ROOT/"fusion_transfer"))
    import run_transfer as rt
    tree = rt.Ensemble(treefile)
    with threadpool_limits(limits=2):
        result = {tag:regenerate(tag,report,rt,tree) for tag in io.TAGS}
    assert (report,old)==audit.completed()
    out = dict(result_sha256=io.digest(RISK/"results.json",True),
               source_sha256=io.digest(Path(__file__),True),tree_sha256=io.digest(treefile),datasets=result)
    dest = HERE/"bounds.json"
    if args.record:
        with dest.open("xb") as f:
            f.write((json.dumps(out,indent=2)+"\n").encode())
    else:
        assert json.loads(dest.read_bytes())==out
    print("PASS",result)


if __name__=="__main__":
    main()
