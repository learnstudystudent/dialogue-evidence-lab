"""Protect the largest possible equal prefixes of two rankings at all budgets.

Both inputs are ordered lists without duplicates, on the same candidate set
or truncated to a common depth. Only the shared *input depth* is required.
No scores or labels are used. Ties are broken in favor of history.
"""
from itertools import permutations


def merge(current,history):
    """Return the merged unique IDs and the certified depth at each budget.

    depth[k] is the largest d such that BOTH top-d lists fit at budget k.
    depth[0] is zero. A truncated input can certify at most its own depth.
    """
    a,b=tuple(current),tuple(history)
    if len(a)!=len(b) or len(set(a))!=len(a) or len(set(b))!=len(b):
        raise ValueError("equal lengths without duplicate IDs required")
    result=[]
    seen=set()
    depth=[0]
    for i,(x,y) in enumerate(zip(a,b),1):
        for item in (y,x):
            if item not in seen:
                seen.add(item)
                result.append(item)
                depth.append(i-1)
        depth[-1]=i
    return result,depth


def check():
    instances=checks=0
    for n in range(7):
        a=tuple(range(n))
        for b in permutations(a):
            z,d=merge(a,b)
            assert z==sorted(a,key=lambda i:(min(a.index(i),b.index(i)),b.index(i)))
            instances+=1
            for k in range(len(z)+1):
                top=set(z[:k])
                union=lambda j:set(a[:j])|set(b[:j])
                assert union(d[k])<=top
                assert d[k]==n or len(union(d[k]+1))>k
                assert d[k]>=k//2
                checks+=1
    assert merge([4,5],[6,7])==([6,4,7,5],[0,0,1,1,2])
    for x,y in (([1],[1,2]),([1,1],[1,2]),([1,2],[1,1])):
        try:
            merge(x,y)
        except ValueError:
            continue
        raise AssertionError("bad input accepted")
    print("PASS",instances,"relative orders",checks,"budgets")


if __name__=="__main__":
    check()
