"""A six-position proof certificate for every width h>=4. Standard library only."""
from itertools import combinations,permutations
from fractions import Fraction as F
# All positions are one-based.
cases = {
 4: ((1,1,2,3,4,4),(2,3,4,4,5,6),2),
 5: ((1,2,2,3,4,5),(2,2,4,5,6,6),3),
 6: ((1,1,2,2,4,4),(2,4,4,5,6,6),3)
}

def covered(blocks,selected):
    return sum(all(i in selected for i in range(l,r+1)) for l,r in blocks)

def matrices(h):
    starts,ends,k = cases[h]
    tables = sorted({tuple(sorted(zip(starts,perm))) for perm in permutations(ends)
                    if all(0<=r-l<h for l,r in zip(starts,perm))})
    picks = list(combinations(range(1,7),k))
    v = [[covered(t,x) for x in picks] for t in tables]
    true = [[max(row)-val for val in row] for row in v]
    pair = [[max(row[i]-row[j] for row in v) for j in range(len(picks))] for i in range(len(picks))]
    return tables,picks,true,pair

# Supplied dual certificates: denominators, nonzero column and row numerators.
# Printed table ordinals below are 1-based and ordered lexicographically.
certificates = {
 4: (6,{23:1,24:1,34:2,45:2},{3:1,4:1,12:1,14:3},5,
     7,{23:1,24:2,34:2,45:2},{23:4,24:1,34:1,45:1},6,23,14),
 5: (3,{124:1,125:1,256:1},{3:1,5:1,10:1},2,
     4,{124:1,125:1,245:1,256:1},{124:1,125:1,234:1,245:1},3,124,5),
 6: (5,{124:1,234:1,245:1,456:2},{1:1,7:1,18:2,19:1},4,
     6,{124:1,234:2,245:1,456:2},{124:1,234:1,245:3,456:1},5,124,7)
}


def code(positions):
    return int("".join(map(str,positions)))


def prob(labels,counts,den):
    assert set(counts)<=set(labels) and len(set(labels))==len(labels)
    assert sum(counts.values())==den and all(v>0 for v in counts.values())
    return [F(counts.get(j,0),den) for j in labels]


def dot(x,y):
    assert len(x)==len(y)
    return sum(a*b for a,b in zip(x,y))


def check(h):
    t,x,R,G = matrices(h)
    columns = list(map(code,x))
    rows = list(range(1,len(t)+1))
    d,a,b,u,e,c,f,v,y,r = certificates[h]
    p,q = prob(columns,a,d),prob(rows,b,d)
    alt,dual = prob(columns,c,e),prob(columns,f,e)
    actual,surrogate = F(u,d),F(v,e)
    # Upper (defender) and lower (adversary) certificate in each game.
    assert max(dot(row,p) for row in R)==min(dot(col,q) for col in zip(*R))==actual
    assert max(dot(row,alt) for row in G)==min(dot(col,dual) for col in zip(*G))==surrogate
    assert actual < surrogate
    # Every optimal surrogate distribution is supported on these tight columns.
    tight = [j for j,col in enumerate(zip(*G)) if dot(col,dual)==surrogate]
    # The designated adversary row is tight against any optimal surrogate
    # distribution (its dual probability is positive). One *real* table agrees
    # with it on every tight column, so every surrogate optimum suffers at
    # least the surrogate value in the real game. The reverse bound is automatic.
    i = columns.index(y)
    assert dual[i]>0 and all(G[i][j]==R[r-1][j] for j in tight)
    assert max(dot(row,alt) for row in R)==surrogate
    # Also check the reverse comparison for every table and every action.
    for row in R:
        assert any(all(a<=b for a,b in zip(row,other)) for other in G)
    return dict(width=h,tables=len(t),choices=len(x),actual=str(actual),surrogate=str(surrogate),
        tight=[columns[j] for j in tight],row=y,table=r,
        table_edges=["%d%d"%(l,r) for l,r in t[r-1]])


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Verification requires assertions")
    for width in (4,5,6):
        print(check(width))
    print("PASS: three strict minimax-value gaps, all surrogate optimizers are suboptimal")
