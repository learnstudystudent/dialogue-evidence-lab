"""Finite oracle for arbitrary deletions, optimal field certificates and calibration."""
from itertools import product,combinations
from math import inf
import argparse
from engine.window import scan,critical_score,signature,window


def require(x):
    if not x:
        raise AssertionError("oracle disagrees")


def replay(a,k):
    """Directly edit the input for every admissible deletion set."""
    return tuple(next(((i,x) for i,x in reversed(list(enumerate(a))) if i not in drop and x is not None),
               None) for r in range(k+1) for drop in combinations(range(len(a)),r))


def result(full=False):
    count=dict(history_pairs=0,scans=0,certificates=0,all_subsets_checked=0,invalid_rejected=0)
    alphabet=(None,"A","B")
    for n in range(5 if full else 4):
        seq=list(product(alphabet,repeat=n))
        masks=list(product((False,True),repeat=n))
        for k in range(n+1):
            key=k if k<n else None
            outputs={x:replay(x,k) for x in seq}
            signatures={x:signature(x,key) for x in seq}
            for v in seq:
                live=set(window(v,key))
                for u in seq:
                    require((outputs[u]==outputs[v])==(signatures[u]==signatures[v])==
                            all(v[i]==u[i] for i in live))
                    count["history_pairs"]+=1
                # For any set allowed to change freely, can it alter the view?
                for free in masks:
                    relevant=any(i in live and ok for i,ok in enumerate(free))
                    hazard=any(outputs[v]!=outputs[u] and all(ok or a==b for ok,a,b in zip(free,u,v))
                               for u in seq)
                    require(relevant==hazard)
                    count["all_subsets_checked"]+=1
            for mask in masks:
                scores=[0 if yes else 1 for yes in mask]  # ties belong to review
                for a in seq:
                    for b in seq:
                        asked=[]
                        def reply(i):
                            asked.append(i)
                            return b[i]
                        res=scan(a,scores,0,key,reply)
                        full_mix=tuple(y if ok else x for ok,x,y in zip(mask,a,b))
                        require(outputs[res.final]==outputs[full_mix] and res.view==signatures[full_mix])
                        err=outputs[res.final]!=outputs[b]
                        require(err==(critical_score(b,a,scores,key)>0))
                        require(tuple(asked)==res.asked==tuple(i for i in window(full_mix,key) if mask[i]))
                        count["scans"]+=1
                        if full_mix==b:
                            # The free-subset test above proves necessity and sufficiency.
                            require(set(asked)=={i for i in window(b,key) if mask[i]})
                            count["certificates"]+=1
    for f in [lambda:signature((False,),None),lambda:signature("bad",0),
              lambda:signature([],True),lambda:signature((None,),-1),
              lambda:scan(["a"],[inf],0,0,None),lambda:scan([],[],float("nan"),1,lambda i:None),
              lambda:scan(["a"],[0],1,0,lambda i:""),lambda:critical_score([],["x"],[.5],0)]:
        try:
            f()
        except ValueError:
            count["invalid_rejected"]+=1
        else:
            raise AssertionError("invalid input accepted")
    return count


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--full",action="store_true")
    print(result(p.parse_args().full))
