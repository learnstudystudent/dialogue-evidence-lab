"""Exact certification by transportation potentials, without table enumeration."""
from itertools import combinations
from fractions import Fraction
from collections import Counter
from pathlib import Path
import json
import argparse


# One-based. The numeric table identifiers label concrete witnesses only.
# No conclusion assumes a table index or a particular ordering of other couplings.
DATA = {
    4: dict(start="112344", end="234456", k=2, q=6,
            tables={3:"12 13 24 36 44 45", 4:"12 13 25 34 44 46",
                    12:"13 14 22 35 44 46", 14:"14 14 22 33 45 46"},
            p0={"23":1, "24":1, "34":2, "45":2},
            p1={"23":1, "24":2, "34":2, "45":2},
            lower0={3:1, 4:1, 12:1, 14:3},
            lower1={"23":4, "24":1, "34":1, "45":1},
            joint={3:1, 4:1, 14:4}, y="24", same="23", t=14),
    5: dict(start="122345", end="224566", k=3, q=3,
            tables={3:"12 22 24 36 46 55", 5:"12 22 25 36 44 56",
                    10:"14 22 22 35 46 56", 7:"12 22 26 34 46 55",
                    8:"12 22 26 35 44 56", 13:"15 22 22 34 46 56"},
            p0={"124":1, "125":1, "256":1},
            p1={"124":1, "125":1, "245":1, "256":1},
            lower0={3:1, 5:1, 10:1},
            lower1={"124":1, "125":1, "234":1, "245":1},
            joint={7:1, 8:1, 13:1}, y="245", same="124", t=5),
    6: dict(start="112244", end="244566", k=3, q=5,
            tables={1:"12 14 24 25 46 46", 7:"12 15 26 26 44 44",
                    18:"14 16 22 26 44 45", 19:"15 16 22 24 44 46"},
            p0={"124":1, "234":1, "245":1, "456":2},
            p1={"124":1, "234":2, "245":1, "456":2},
            lower0={1:1, 7:1, 18:2, 19:1},
            lower1={"124":1, "234":1, "245":3, "456":1},
            joint={1:1, 7:1, 18:3}, y="234", same="124", t=7)
}

def require(cond, info="certificate failed"):
    if not cond:
        raise ValueError(info)


def validate_table(table, data, costs):
    require(set(table)<=costs.keys() and all(type(m) is int and m>=0 for m in table.values()))
    for k,s in enumerate(("start","end")):
        for i in "123456":
            require(sum(m for edge,m in table.items() if edge[k]==i)==data[s].count(i))


def validate_transport(data, costs, table, alpha, beta):
    """Pure weak duality. The upper bound applies to every real coupling."""
    validate_table(table, data, costs)
    require(all(alpha[i]+beta[j]>=v for (i,j),v in costs.items()))
    primal = sum(table.get(e,0)*v for e,v in costs.items())
    dual = sum(alpha[i] for i in data["start"]) + sum(beta[j] for j in data["end"])
    require(dual==primal)
    return primal


def transport(data, costs):
    """Cancel positive residual cycles. Verify each output from scratch."""
    require(all(type(v) is int for v in costs.values()))
    table = Counter(i+j for i,j in zip(data["start"],data["end"]))
    validate_table(table,data,costs)
    # 0..5 supply nodes, 6..11 demand nodes.
    while True:
        arcs = []
        for e,c in costs.items():
            u,v = int(e[0])-1,int(e[1])+5
            arcs.append((u,v,c,e,1))
            if table[e]:
                arcs.append((v,u,-c,e,-1))
        z = [0]*12
        pred = [None]*12
        for _ in range(12):
            changed = None
            for u,v,c,e,sign in arcs:
                if z[v]<z[u]+c:
                    z[v] = z[u]+c
                    pred[v] = u,c,e,sign
                    changed = v
            if changed is None:
                a = {str(i+1):-z[i] for i in range(6)}
                b = {str(i+1):z[i+6] for i in range(6)}
                value = validate_transport(data,costs,table,a,b)
                return value, +table, a, b
        cur = changed
        for _ in range(12):
            cur = pred[cur][0]
        first,cycle = cur,[]
        while True:
            cur,c,e,sign = pred[cur]
            cycle.append((c,e,sign))
            if cur==first:
                break
        require(sum(c for c,_,_ in cycle)>0)
        step = min(table[e] for _,e,s in cycle if s==-1)
        require(step>0)
        for _,e,s in cycle:
            table[e]+=s*step


def weighted(value, weights):
    return sum(value[k]*v for k,v in weights.items())


def mix(value, weights):
    return Fraction(weighted(value,weights),sum(weights.values()))


# The six-position examples fit the same four-choice pattern. For each width:
# * J is the common set of undominated candidate actions in the reduced game.
# * coeff is the per-cell affine upper bound on the exceptional row, (offset,slope).
# * indices maps each row of the reduced true game to its physical witness.
# * weight is the sharp combined lower certificate.
# * direction describes the unique affine optimizer p(a)=offset+a*direction.
REDUCTION = {
    4: dict(J=("23","24","34","45"), cell="22", mix=(3,12), indices=(14,12,4,3),
            coeff=((2,-1),(0,0),(0,1),(0,1)), weight={3:1,4:1,14:4},
            direction=(1,-5,2,2)),
    5: dict(J=("124","125","245","256"), cell="12", mix=(10,3), indices=(5,3,None,10),
            coeff=((1,-1),(1,-1),(0,0),(0,1)), weight={3:1,5:1,10:1},
            direction=(1,1,-3,1)),
    6: dict(J=("124","234","245","456"), cell="22", mix=(1,19), indices=(7,19,18,1),
            coeff=((1,0),(0,0),(2,-1),(0,1)), weight={1:1,7:1,18:3},
            direction=(1,-4,1,2)),
}


def rank(rows):
    mat = [list(map(Fraction,r)) for r in rows]
    m = 0
    for j in range(len(mat[0])):
        i = next((i for i in range(m,len(mat)) if mat[i][j]),None)
        if i is None:
            continue
        mat[m],mat[i] = mat[i],mat[m]
        for i in range(m+1,len(mat)):
            ratio = mat[i][j]/mat[m][j]
            mat[i] = [b-ratio*a for a,b in zip(mat[m],mat[i])]
        m+=1
    return m


def necessary(rows):
    # Supply a strict maximizer for every row within the four-column game.
    remaining = set(range(len(rows)))
    out = {}
    for den in range(1,17):
        for a,b,c in combinations(range(den+3),3):
            p = [a,b-a-1,c-b-1,den+2-c]
            require(min(p)>=0 and sum(p)==den)
            vals = [sum(x*y for x,y in zip(row,p)) for row in rows]
            i = vals.index(max(vals))
            if i in remaining and vals.count(vals[i])==1:
                out[i] = dict(weights=p,values=vals)
                remaining.remove(i)
            if not remaining:
                return [out[i] for i in range(len(rows))]
    raise ValueError("A row did not receive a strict witness")


def reduced(data, red, cover, g, A, transport_bound):
    J = red["J"]
    y = data["y"]
    h0 = red["weight"]
    lower0 = data["lower0"]
    q = data["q"]
    # Exact pair dominance implies dominance simultaneously on all couplings.
    dominated = {j:[] for j in J}
    for x in cover:
        if x not in J:
            val,j = min((g[x][j],j) for j in J)
            require(val<=0)
            dominated[j].append(x or "-")
    for j in J:
        require(all(g[j][k]>0 for k in J if k!=j))
        # No other feasible action strictly or weakly dominates a member of J.
        require(all(g[j][x]>0 for x in cover if x!=j))
    require(set(i for i in red["indices"] if i is not None)==set(lower0))
    for j,i in zip(J,red["indices"]):
        if j!=y:
            require(i is not None and all(g[j][x]==A[i][x] for x in J))
    # The row corresponding to y has no common maximizing coupling.
    # Certify for any legal real table P that its entry against x is <=
    # offset + slope * P[cell], which is bounded by an affine mixture
    # of two real rows. The other rows have already been verified above.
    cell = red["cell"]
    i0,i1 = red["mix"]
    require(i0 in lower0 and i1 in lower0)
    require(transport_bound({e:int(e==cell) for e in cover[""]})==1)
    for x,(offset,slope) in zip(J,red["coeff"]):
        val = transport_bound({e:cover[y][e]-cover[x][e]-slope*(e==cell) for e in cover[""]})
        require(val<=offset and offset<=A[i0][x] and offset+slope<=A[i1][x])
    # Every reduced true row comes from a legal physical table. Strict
    # maximizers certify irredundancy among the rows of each reduced list.
    ids = [i for i in red["indices"] if i is not None]
    T = [[A[i][x] for x in J] for i in ids]
    G = [[g[j][x] for x in J] for j in J]
    Tcrit,Gcrit = necessary(T),necessary(G)
    # Lower certificates on every column. Equality implies exact support.
    def cost(w,x):
        return sum(A[i][x]*v for i,v in w.items())
    require(sum(h0.values())==q and all(v>0 for v in h0.values()))
    require(set(h0)<=set(ids))
    slack = {x:cost(h0,x)+g[y][x]-q for x in cover}
    require(min(slack.values())==0 and set(x for x,v in slack.items() if v==0)==set(J))
    J0 = [x for x in cover if cost(lower0,x)*q==(q-1)*sum(lower0.values())]
    require(set(J0)==set(data["p0"]))
    mat0 = [[A[i][x] for x in J0] for i in lower0]
    mat = [[1]*4]+[[A[i][x] for x in J] for i in h0]
    require(rank(mat0)==len(J0))
    require(rank(mat)==len(J)==4)
    # Check the proposed affine solution as an identity using the constant
    # and linear coefficients. At the two parameter endpoints it must
    # agree with the original distributions and be probability-valued.
    offset = [int(x==y) for x in J]
    direction = red["direction"]
    require(sum(offset)==1 and sum(direction)==0)
    for i in h0:
        require(sum(A[i][x]*u for x,u in zip(J,offset))==1)
        require(sum(A[i][x]*v for x,v in zip(J,direction))==-1)
    require(sum(g[y][x]*u for x,u in zip(J,offset))==0)
    require(sum(g[y][x]*v for x,v in zip(J,direction))==q)
    for den,p in [(q,data["p0"]),(q+1,data["p1"])]:
        require(all(den*u+v==p.get(x,0) for x,u,v in zip(J,offset,direction)))
    # One regression: deleting A19 in the unrestricted case spuriously
    # lowers the value at this selected strategy from 1 to 3/4.
    if 19 in ids:
        z = {"124":1,"245":1,"456":2}
        require(mix(A[19],z)==1)
        require(max(mix(A[i],z) for i in ids if i!=19)==Fraction(3,4))
    return dict(ordered_choices=J,dominance=dominated,physical_labels=ids,
                true_rows=T,pair_rows=G,needed_true=Tcrit,needed_pair=Gcrit,
                unique_true_support=J0,rank_true=rank(mat0),rank_frontier=rank(mat),
                sharp_A_weights=h0,sharp_G_label=y,sharp_tight=[x for x in cover if slack[x]==0],
                p_offset=offset,p_direction=direction)


def audit(h):
    data = DATA[h]
    q = data["q"]
    x0,x1 = data["p0"],data["p1"]
    r,s = Fraction(q-1,q),Fraction(q,q+1)
    choices = ["".join(x) for k in range(data["k"]+1) for x in combinations("123456",k)]
    edges = [str(i)+str(j) for i in range(1,7) for j in range(i,min(i+h,7))]
    # Every action of size <= k, empty included. No completion argument needed.
    cover = {x:{e:int(all(str(i) in x for i in range(int(e[0]),int(e[1])+1))) for e in edges}
             for x in choices}
    for key in ("p0","p1","lower1","lower0","joint"):
        w = data[key]
        require(set(w)<=set(data["tables"] if key in ("lower0","joint") else choices))
        require(all(type(z) is int and z>0 for z in w.values()))
    g = {}
    solves = 0
    # Evaluate each pair by an LP on the original allowed cells.
    for y in choices:
        g[y] = {}
        for x in choices:
            c = {e:cover[y][e]-cover[x][e] for e in edges}
            g[y][x],table,a,b = transport(data,c)
            solves+=1
    # True scores only need a few dual certificates and legal primal witnesses.
    def real(p):
        nonlocal solves
        vals = {}
        den = sum(p.values())
        for y in choices:
            c = {e:sum(v*(cover[y][e]-cover[x][e]) for x,v in p.items()) for e in edges}
            vals[y] = Fraction(transport(data,c)[0],den)
            solves+=1
        return max(vals.values())
    def pair(p):
        return max(mix(row,p) for row in g.values())
    require((real(x0),pair(x0))==(r,Fraction(1)))
    require((real(x1),pair(x1))==(s,s))
    # Lower bounds on every distribution by pointwise comparison.
    A = {}
    for i,t in data["tables"].items():
        z = Counter(t.split())
        validate_table(z,data,cover[""])
        V = {x:weighted(cover[x],z) for x in choices}
        A[i] = {x:max(V.values())-V[x] for x in choices}
    def at(M,x,w):
        return sum(row[x]*w.get(i,0) for i,row in M.items())
    l0,l1 = data["lower0"],data["lower1"]
    require(min(Fraction(at(A,x,l0),sum(l0.values())) for x in choices)==r)
    require(min(Fraction(at(g,x,l1),sum(l1.values())) for x in choices)==s)
    tight = [x for x in choices if Fraction(at(g,x,l1),sum(l1.values()))==s]
    require(l1[data["same"]]>0 and all(A[data["t"]][x]==g[data["same"]][x] for x in tight))
    require(sum(data["joint"].values())==q)
    slack = {x:at(A,x,data["joint"])+g[data["y"]][x]-q for x in choices}
    require(min(slack.values())==0)
    def transport_bound(c):
        nonlocal solves
        solves+=1
        return transport(data,c)[0]
    red = reduced(data,REDUCTION[h],cover,g,A,transport_bound)
    # Optional consistency checks on exact interpolated mixtures.
    for num in range(1,10):
        z = {x:x0.get(x,0)*(10-num)*sum(x1.values())+x1.get(x,0)*num*sum(x0.values()) for x in choices}
        z = {x:k for x,k in z.items() if k}
        require(real(z)==((10-num)*r+num*s)/10)
        require(pair(z)==((10-num)+num*s)/10)
    return dict(width=h,nchoices=len(choices),solves=solves,real=str(r),pair=str(s),tight=tight,
                q=q,reduction=red,initial_tight=[x for x in choices if slack[x]==0],max_slack=max(slack.values()))


def report():
    return [audit(h) for h in sorted(DATA)]


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write",action="store_true",help="write aggregate certificates")
    args = ap.parse_args()
    obj = report()
    raw = json.dumps(obj,ensure_ascii=False,indent=2)+"\n"
    dest = Path(__file__).with_name("certificates.json")
    if args.write:
        dest.write_bytes(raw.encode("utf-8"))
    elif dest.exists():
        require(raw.splitlines()==dest.read_text(encoding="utf-8").splitlines(),"snapshot mismatch")
    for r in obj:
        print("h {width}  choices {nchoices}  LPs {solves}  R {real}  G {pair}  q {q}".format(**r))
        red = r["reduction"]
        print("  active ranks",red["rank_true"],red["rank_frontier"],"J",*red["ordered_choices"])
    print("PASS: independent real-transport bounds, joint trade-off and unique optimal decisions")
