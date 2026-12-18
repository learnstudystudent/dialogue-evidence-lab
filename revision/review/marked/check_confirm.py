"""Independent verification of budget-sensitive confirmation claims, stdlib only.

Enumerates every field subset in each test system. No max-flow or shortest-path
implementation and no dependencies on the research code.
"""
from itertools import combinations, product
from random import Random
from pathlib import Path
import json
import argparse


def require(ok, *detail):
    if not ok:
        raise AssertionError(detail)


def term_sum(values, row):
    total = row[0]
    for x,a in row[1]:
        total += values[x]*a
    return total


def run(rules, effects):
    values = []
    for j,row in enumerate(rules):
        values.append(term_sum(values, effects.get(j,row)))
    return values


def compiler(parts, edges, k, hard):
    """Generate the two alternative sets of original equations."""
    n = sum(parts)
    rules, action = [], []
    def node(c, terms):
        require(all(v < len(rules) and a in (-1,1) for v,a in terms))
        if hard:
            require(len(terms) <= 2 and c == 0)
        rules.append((c, terms))
        return len(rules)-1

    def plus(args):
        args = list(args)
        while len(args) > 2:
            args.append(node(0, [(args.pop(),1),(args.pop(),1)]))
        return node(0, [(i,1) for i in args])

    def event(c, parents):
        if hard:
            q = plus(parents)
            x = node(0,[(q,-1)])
            action.append((x,(c,[])))
            return node(0,[(x,1),(q,1)])
        x = node(0,[])
        action.append((x,(c,[(i,1) for i in parents])))
        return x

    start = event(1, [])
    for _ in range(1,k):
        start = event(0, [start])
    x = []
    a,b,_ = parts
    for j in range(n):
        parents = [x[i] for i in range(j) if (i,j) in edges]
        if a <= j < a+b:
            parents.append(start)
        x.append(event(int(j<a), parents))
    last = event(0,x[a:a+b])
    plus([last]+x[a+b:])
    private, shared = action[k:k+n], action[:k]+[action[-1]]
    require(len(private)==n and len(shared)==k+1)
    require(not hard or all(not opt[1] and opt[0] in (0,1) for _,opt in action))
    return rules, private+shared


def whole_family(witnesses, n, k):
    # Safe[D] = no directly observed witness avoiding the deleted private sites D.
    diff = [int(r is not None and r <= k) for r in witnesses]
    for i in range(n):
        for mask in range(1<<n):
            if mask>>i & 1:
                diff[mask] |= diff[mask^(1<<i)]
    return {d for d in range(1<<n) if not diff[(1<<n)-1-d]}


def tripartite_checks():
    results = []
    small_parts = [(1,1,1),(2,1,1),(1,2,1),(1,1,2)]
    for k in (1,2,3):
        graphs = assignments = deletion_checks = 0
        case_parts = small_parts + ([(2,2,1),(2,1,2),(1,2,2)] if k==1 else [])
        for parts in case_parts:
            n = sum(parts)
            color = [i for i,c in enumerate(parts) for _ in range(c)]
            universe = [(i,j) for i,j in combinations(range(n),2) if color[i]!=color[j]]
            for index in range(1<<len(universe)):
                edges = {e for idx,e in enumerate(universe) if index>>idx & 1}
                edge_masks = [(1<<i)|(1<<j) for i,j in edges]
                full_masks = [(1<<i)|(1<<j) for i,j in edges
                              if color[i]==0 and color[j]==2]
                full_masks.extend(1<<i for i in range(n) if color[i]==1)
                hard, hard_opts = compiler(parts,edges,k,True)
                soft, soft_opts = compiler(parts,edges,k,False)
                witness = [None]*(1<<n)
                for mask in range(1<<(n+k+1)):
                    picked = [j for j in range(n+k+1) if mask>>j & 1]
                    p, u = mask & ((1<<n)-1), (mask>>n).bit_count()
                    hval = run(hard,dict(hard_opts[j] for j in picked))[-1]
                    sval = run(soft,dict(soft_opts[j] for j in picked))[-1]
                    require(hval==sval and hval >= 0, parts, edges, mask, k)
                    if not p:
                        require(hval==0, parts,edges,mask)
                    if hval and (witness[p] is None or witness[p] > u):
                        witness[p] = u
                    assignments += 1
                for budget, masks in [(k,edge_masks),(k+1,full_masks)]:
                    actual = whole_family(witness,n,budget)
                    expected = {d for d in range(1<<n) if all(d&m for m in masks)}
                    require(actual==expected,k,parts,edges,budget,actual,expected)
                    deletion_checks += (1<<n)
                graphs += 1
        results.append(dict(k=k, graphs=graphs, configurations_per_representation=assignments,
                            confirmation_sets_both_budgets=deletion_checks))
    return results


def random_case(rng, n, weak, signed):
    def row(j):
        return (rng.randint(-1,1), [(i,rng.choice([-1,0,1]) if signed else 0) for i in range(j)])
    nominal = [row(j) for j in range(n)]
    b = run(nominal,{})
    t = rng.randrange(n) if rng.randrange(4)==0 else n-1
    private = [[row(j) for _ in range(rng.choice([1,1,2]))] for j in range(n)]
    public = [[row(j)] for j in range(n)]
    prices = [rng.randrange(1,8) for _ in range(n)]
    h = []
    for j,(c,w) in enumerate(nominal):
        shifted = run(nominal, {j:(c+1,w)})
        h.append([x-y for x,y in zip(shifted,b)])

    def weight(i,j,e):
        after = [x+y for x,y in zip(b,h[i])]
        return (term_sum(after,e)-term_sum(b,e)
                -term_sum(after,nominal[j])+term_sum(b,nominal[j]))

    incoming = [set() for _ in range(n)]
    for j in range(n):
        for i in range(j):
            if any(weight(i,j,e) for e in private[j]):
                incoming[j].add(i)
    needs_activation = set().union(*incoming)
    for i in range(n):
        if not weak or i in needs_activation:
            public[i].append((b[i]+1,[]))
        else:
            # A residual-zero action, with no nonzero-residual alternative.
            public[i] = [(b[i],[])]
    # Evaluate the original equations under every legally joint assignment.
    options = [[(0,None)]+[(1,e) for e in private[j]]+[(2,e) for e in public[j]]
               for j in range(n)]
    witness = [None]*(1<<n)
    settings = 0
    cache = {}
    for selected in product(*options):
        settings += 1
        p = sum(1<<i for i,(k,e) in enumerate(selected) if k==1)
        u = sum(k==2 for k,e in selected)
        complete = {i:e for i,(k,e) in enumerate(selected) if k}
        shared = {i:e for i,(k,e) in enumerate(selected) if k==2}
        key = tuple((i,c,tuple(w)) for i,(c,w) in shared.items())
        if key not in cache:
            cache[key] = run(nominal,shared)[t]
        value = run(nominal,complete)[t]
        if value!=cache[key] and (witness[p] is None or witness[p]>u):
            witness[p] = u
    # Compute shared tail lengths by enumerating all increasing subsequences.
    tail = [n+1]*n
    for mask in range(1,1<<n):
        sequence = [i for i in range(n) if mask>>i&1]
        if not h[sequence[-1]][t]:
            continue
        if all(any(weight(i,j,e) for e in public[j]) for i,j in zip(sequence,sequence[1:])):
            i = sequence[0]
            tail[i] = min(tail[i],len(sequence)-1)
    starts = {i for i in range(n) if any(term_sum(b,e)!=b[i] for e in private[i])}
    confirmed = forced_cases = boundary_cases = 0
    for budget in range(n+1):
        observed = whole_family(witness,n,budget)
        forced = {j for j in range(n) if (tail[j]<=budget and j in starts)
                  or (tail[j]<budget and incoming[j])}
        always = {j for j in range(n) if all(d>>j&1 for d in observed)}
        require(forced==always, nominal,private,public,budget,forced,always)
        forced_cases += bool(forced)
        predicted = set()
        for d in range(1<<n):
            confirmed += 1
            removed = {i for i in range(n) if d>>i&1}
            if forced-removed:
                continue
            # Reachability only on private sites. Distances were computed above
            # by subset enumeration, and there is no use of a minimum-cut solver.
            seen = set()
            for j in range(n):
                if j not in removed and (j in starts or incoming[j]&seen):
                    seen.add(j)
            if not any(tail[j]==budget for j in seen):
                predicted.add(d)
            elif removed==forced:
                boundary_cases += 1
        require(predicted==observed, nominal,private,public,t,budget,predicted,observed)
        cost = lambda d: sum(prices[i] for i in range(n) if d>>i&1)
        require(min(map(cost,observed)) == min(map(cost,predicted)))
    return settings,confirmed,forced_cases,boundary_cases


def activation_checks():
    rng = Random(316790001)
    stats = []
    for weak in (False,True):
        sums = [0]*4
        for i in range(240):
            vals = random_case(rng,1+i%5,weak,i%3>0)
            sums = [x+y for x,y in zip(sums,vals)]
        stats.append(dict(assumption="predecessors" if weak else "all",
                          systems=240, configurations=sums[0], confirmation_sets=sums[1],
                          budgets_with_forced=sums[2], budgets_requiring_extra=sums[3]))
    return stats


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--out",type=Path)
    args = parser.parse_args()
    result = json.dumps(dict(activation=activation_checks(),tripartite=tripartite_checks()),indent=2)+"\n"
    print(result)
    if args.out:
        args.out.write_text(result,encoding="utf-8")
