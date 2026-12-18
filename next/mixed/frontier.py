"""Exact tradeoff inequalities, in mass units, for the six-position examples."""
from fractions import Fraction as F
from boundary import matrices, code, certificates, prob, check, dot

# q, real table numbers (one-based) with multiplicities, one row of the pair game
rows = {4: (6,{3:1,4:1,14:4},24),
        5: (3,{3:1,5:1,10:1},245),
        6: (5,{1:1,7:1,18:3},234)}


def verify(h):
    check(h)
    q,nums,y = rows[h]
    tables,picks,A,G = matrices(h)
    cols = list(map(code,picks))
    assert sum(nums.values())==q and all(v>0 for v in nums.values())
    margin = [sum(m*A[i-1][j] for i,m in nums.items())+G[cols.index(y)][j]-q
              for j in range(len(cols))]
    assert min(margin)==0 and all(z>=0 for z in margin)
    d,a,_,_,e,c,_,_,_,_ = certificates[h]
    p = prob(cols,a,d)
    s = prob(cols,c,e)
    def values(m):
        return (max(dot(z,m) for z in A),max(dot(z,m) for z in G))
    assert values(p)==(F(q-1,q),F(1))
    assert values(s)==(F(q,q+1),F(q,q+1))
    # Exact interpolation is a consequence of convexity and the row inequality.
    # These sample points are additional checks only.
    for j in range(101):
        r = F(j,100)
        m = [r*u+(1-r)*v for u,v in zip(p,s)]
        R,B = values(m)
        assert B==r+(1-r)*F(q,q+1) and q*R+B==q
    return q,margin


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    for h in rows:
        print("h",h,"q and all scaled slacks",verify(h))
    print("PASS: exact frontier inequalities and both endpoints")
