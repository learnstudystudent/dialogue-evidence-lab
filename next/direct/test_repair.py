"""Check against all minimum cuts. Integral capacities, no SciPy or model required."""
from itertools import product
from random import Random
from repair import reconcile


def cut(a,b,gaps,h):
    n = len(a)
    best = sum(a)
    for side in product((0,1),repeat=n):
        neighbors = {j for i,in_s in enumerate(side) if in_s
                     for j in range(i,min(n,i+h)) if not any(gaps[i:j])}
        cost = sum(x for x,k in zip(a,side) if not k)+sum(b[j] for j in neighbors)
        best = min(best,cost)
    return best


def case(a,b,gaps,h):
    v,w,p = reconcile(a,b,gaps,h)
    assert sum(v)==sum(w)==cut(a,b,gaps,h)
    assert all(v[i]<=a[i] and w[i]<=b[i] for i in range(len(a)))
    assert all(i<=j<i+h and z>0 and not any(gaps[i:j]) for i,j,z in p)
    assert all(x[0]<=y[0] and x[1]<=y[1] for x,y in zip(p,p[1:]))
    assert len(p)<=2*len(a)-1


def test():
    count = 0
    for n in range(1,4):
        for u in product(range(3),repeat=2*n):
            for g in product([0,1],repeat=n-1):
                for h in range(1,n+1):
                    case(u[:n],u[n:],g+(1,),h)
                    count += 1
    rng = Random(20261216)
    for _ in range(500):
        n = rng.randint(4,10)
        case([rng.randrange(100) for _ in range(n)],[rng.randrange(100) for _ in range(n)],
             [rng.random()<.15 for _ in range(n)],rng.randint(1,n))
        count += 1
    print("PASS",count,"maximum matched masses")


if __name__=="__main__":
    test()
