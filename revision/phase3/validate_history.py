"""Direct two-field replay under all nonempty downsets of three turn erasures."""
from itertools import product
from collections import Counter
import argparse
from random import Random
from engine.history import review,score_dialogue,permissions


def require(ok):
    if not ok:
        raise AssertionError("turn erasure oracle mismatch")


def policies(n):
    seq=tuple(frozenset(i for i in range(n) if mask>>i&1) for mask in range(1<<n))
    for m in range(1,1<<len(seq),2):
        f=frozenset(a for i,a in enumerate(seq) if m>>i&1)
        if all(a-{i} in f for a in f for i in a):
            yield f


def view(x,drop):
    return {j:next(((i,row[j]) for i,row in reversed(list(enumerate(x))) if i not in drop and row[j]),
                   None) for j in x[0]}


def result(full=False):
    rng=Random(518273)
    stats=Counter()
    def draw(vals):
        return [{j:rng.choice(vals) for j in "ab"} for i in range(3)]
    for policy in policies(3):
        stats["policies"]+=1
        ok=policy.__contains__
        for _ in range(600 if full else 32):
            p=draw((None,"A","B"))
            gold=draw((None,"A","B"))
            scores=draw((0,1))
            mix=[{j:p[i][j] if scores[i][j] else gold[i][j] for j in "ab"} for i in range(3)]
            calls=[]
            def respond(i,slots):
                calls.append((i,slots))
                return {j:gold[i][j] for j in slots}
            out=review(p,scores,0,ok,respond)
            require(tuple(calls)==out.questions and len({i for i,s in calls})==len(calls))
            error=False
            for drop in policy:
                stats["erasures"]+=1
                require(out.display(drop)==view(mix,drop))
                error|=out.display(drop)!=view(gold,drop)
            require(error==(score_dialogue(gold,p,scores,ok)>0))
            necessary=set()
            for i,j in product(range(3),"ab"):
                if scores[i][j]:
                    continue
                alt=[r.copy() for r in mix]
                alt[i][j]="A" if mix[i][j] is None else None
                if any(view(alt,drop)!=view(mix,drop) for drop in policy):
                    necessary.add((i,j))
            require(necessary=={(i,j) for i,js in calls for j in js})
            stats["scans"]+=1
            stats["checks"]+=len(necessary)
            stats["turns"]+=len(calls)
    f=permissions([2,0,1],2,protected=[1])
    require(f(frozenset([0])) and not f(frozenset([0,2])) and not f(frozenset([1])))
    u=review([{"x":"a"},{"x":"b"}],[{"x":0},{"x":1}],0,permissions([0,0],0,[1]),lambda i,js:{})
    require(u.questions==() and u.display()=={"x":(1,"b")})
    for d in [(1,),(True,),(2,)]:
        try:
            u.display(d)
        except ValueError:
            continue
        raise AssertionError("illegal deletion accepted")
    return dict(stats)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--full",action="store_true")
    print(result(p.parse_args().full))
