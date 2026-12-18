"""Maximum retained endpoint mass on ordered disjoint runs."""
from collections import deque
from numbers import Integral


def reconcile(start,end,breaks=None,width=3):
    """Return repaired margins and one sparse witness as (start, end, mass) triples.

    Masses need not have matching totals. Positions and endpoints are zero-based,
    ranges inclusive. breaks[i] means that i and i+1 are not neighbors.
    """
    a,b = list(start),list(end)
    n = len(a)
    gaps = [False]*n if breaks is None else list(breaks)
    if not n or n!=len(b) or len(gaps)!=n or type(width) is not int or width<1:
        raise ValueError("incompatible input dimensions or invalid width")
    if any(not isinstance(x,Integral) or x<0 for x in a+b):
        raise ValueError("nonnegative integer masses required")
    left,right = [0]*n,[0]*n
    queue,edges = deque(),[]
    for j in range(n):
        if j and gaps[j-1]:
            queue.clear()
        while queue and j-queue[0][0]>=width:
            queue.popleft()
        if a[j]:
            queue.append([j,int(a[j])])
        need = int(b[j])
        while need and queue:
            i,mass = queue[0]
            v = min(mass,need)
            left[i] += v
            right[j] += v
            edges.append((i,j,v))
            need -= v
            if mass==v:
                queue.popleft()
            else:
                queue[0][1] -= v
    return left,right,edges
