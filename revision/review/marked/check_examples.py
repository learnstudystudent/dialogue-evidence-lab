"""Independent direct evaluations for the marked-chain audit. Standard library only.

No imports from the solver. No shortest-path routines. Numbering is zero-based.
Rows of equations contain (constant, [(source, multiplier), ...]).
"""
import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
from random import Random


def require(ok, *data):
    if not ok:
        raise AssertionError(data)


def run(rows, changes, target=-1):
    y = []
    for j, row in enumerate(rows):
        c, entries = changes.get(j, row)
        y.append(c + sum(y[i]*v for i,v in entries))
    return y[target]


def examples():
    zero, one, copy = (0, ()), (1, ()), (0, [(0,1)])
    rows = [zero, copy]
    require(run(rows,{0:one}) == 1)
    require(run(rows,{1:(-1,[(0,1)])}) == -1)
    require(run(rows,{0:one, 1:(-1,[(0,1)])}) == 0)
    require(run(rows,{0:one, 1:zero}) == run(rows,{1:zero}) == 0)
    require(run([zero,zero],{0:one, 1:copy}) == 1)
    require(run([zero,zero],{0:one}) == run([zero,zero],{1:copy}) == 0)
    require(run([one,copy],{1:zero}) - run([one,copy],{}) == -1)
    require(run([zero,copy,(0, [(0,1),(1,-1)])],{0:one}) == 0)
    p = (Fraction(3,5), ())
    rows = [zero,zero,(0,[(0,1),(1,1)])]
    require(run(rows,{0:p}) < 1 and run(rows,{1:p}) < 1 and run(rows,{0:p,1:p}) > 1)
    require(run([zero,zero],{0:one, 1:one},0) == run([zero,zero],{0:one},0) == 1)


def affine_checks():
    """Compare direct finite differences with products, including zero propagation."""
    rng = Random(17897)
    sets = minima = products = 0
    systems = 400
    for _ in range(systems):
        n = rng.randint(1,6)

        def row(j):
            return (rng.randint(-1,1), [(i,rng.randint(-1,1)) for i in range(j)])
        nominal = [row(j) for j in range(n)]
        # One concrete alternative per field on this trial.
        changes = [row(j) for j in range(n)]
        private = rng.randrange(1,1<<n)
        t = rng.randrange(n)
        b = [run(nominal,{},i) for i in range(n)]
        # Inject a unit increment *into the old equation*, not a clamp.
        h = [[run(nominal,{j:(c+1,w)},i)-b[i] for i in range(n)]
             for j,(c,w) in enumerate(nominal)]
        g, delta = {}, {}
        for mask in range(1<<n):
            members = [j for j in range(n) if mask>>j & 1]
            chosen = {j:changes[j] for j in members}
            public = {j:changes[j] for j in members if not private>>j & 1}
            delta[mask] = run(nominal,chosen,t)-run(nominal,public,t)
            # Recover a coefficient by a signed sum of directly evaluated outcomes.
            value = sum(((-1)**((mask^part).bit_count()))*delta[part] for part in delta
                        if part & mask == part)
            g[mask] = value
            prediction = 0
            if mask & private:
                head = members[0]
                c,w = changes[head]
                prediction = c+sum(b[i]*v for i,v in w)-b[head]
                for u,v in zip(members,members[1:]):
                    prediction *= (sum(h[u][i]*k for i,k in changes[v][1])
                                   -sum(h[u][i]*k for i,k in nominal[v][1]))
                prediction *= h[members[-1]][t]
                products += 1
            require(prediction == value, mask, nominal, changes, private, t, value, prediction)
            sets += 1

        denied = [3 << j for j in range(n-1) if rng.randrange(2)]
        def minimal(table):
            valid = [k for k,v in table.items() if v and all(k&x != x for x in denied)]
            return {k for k in valid if all(a == k or a&k != a for a in valid)}
        require(minimal(g) == minimal(delta), nominal, changes, private, t, denied)
        minima += len(minimal(g))
    return dict(systems=systems, evaluated_sets=sets, marked_products=products, minimal_sets=minima)


def build(clauses):
    # Compile a layered 3-CNF construction directly into local affine equations.
    variables = sorted({abs(v) for clause in clauses for v in clause})
    rows, sites, depths = [], [], []
    conflicts = []
    def add(row):
        idx = len(rows)
        require(len(row[1]) <= 2)
        require(row[0] == 0 and all(0 <= i < idx and k in (-1,1) for i,k in row[1]))
        rows.append(row)
        return idx

    def vertex(parents, layer):
        deps = list(parents)
        while len(deps) > 2:
            a,b = deps.pop(),deps.pop()
            deps.append(add((0,[(a,1),(b,1)])))
        q = add((0,[(i,1) for i in deps]))
        x = add((0,[(q,1)]))
        sites.append(x)
        depths.append(layer)
        return add((0,[(x,1),(q,-1)]))

    layer = 0
    previous = [vertex([],layer)]
    forbidden_with = {}
    for variable in variables:
        occurrences = [(c,r,w) for c,clause in enumerate(clauses)
                       for r,w in enumerate(clause) if abs(w)==variable]
        branches = [previous,previous]
        for c,r,w in occurrences:
            layer += 1
            # branch 0 = False, branch 1 = True
            forbidden_with[c,r] = len(sites)+int(w<0)
            branches = [[vertex(branches[0],layer)],[vertex(branches[1],layer)]]
        previous = branches[0]+branches[1]
    for c,clause in enumerate(clauses):
        layer += 1
        current = []
        for r in range(len(clause)):
            conflicts.append((forbidden_with[c,r],len(sites)))
            current.append(vertex(previous,layer))
        previous = current
    layer += 1
    terminal = vertex(previous,layer)
    require(terminal == len(rows)-1)
    require(len(set(i for e in conflicts for i in e)) == 2*len(conflicts))
    return variables, rows, sites, depths, conflicts


def truth(clauses,variables):
    counts = []
    for bits in product((False,True),repeat=len(variables)):
        assignment = dict(zip(variables,bits))
        counts.append(prod(sum(assignment[abs(w)] == (w>0) for w in clause) for clause in clauses))
    return sum(bool(y) for y in counts), sum(counts)


def reduction_checks():
    cases = [
        [(1,1,1)], [(1,1,1),(-1,-1,-1)], [(1,-1,-1), (1,1,-1)],
        [(1,-2,3),(-1,2,-3)], [(1,-1,2), (1,2,-2)],
    ]
    reports = []
    for clauses in cases:
        variables,rows,sites,levels,pairs = build(clauses)
        sat, path_total = truth(clauses,variables)
        denied = [(1<<a)|(1<<b) for a,b in pairs]
        optimum = None
        checked = minimizers = distinguishing = 0
        # Check all allowed subsets, including those with extra actions and
        # those with no private action. No optimization or path computation.
        for mask in range(1<<len(sites)):
            if any(mask&x == x for x in denied):
                continue
            checked += 1
            all_changes = {v:(int(k==0),()) for k,v in enumerate(sites) if mask>>k & 1}
            common = {k:x for k,x in all_changes.items() if k != sites[0]}
            base = run(rows,common)
            actual = run(rows,all_changes)
            require(base == 0, mask)
            if actual == base:
                continue
            require(mask&1 and (-1)**levels[-1]*actual > 0, mask, actual)
            distinguishing += 1
            price = mask.bit_count()
            if optimum is None or price < optimum:
                optimum, minimizers = price, 0
            if price == optimum:
                minimizers += 1
        require(optimum == (levels[-1]+1 if sat else None), clauses, sat, optimum)
        require(minimizers == path_total, clauses, path_total, minimizers)
        reports.append(dict(clauses=clauses, equations=len(rows), actions=len(sites),
                            conflicts=len(pairs), checked_legal_sets=checked,
                            satisfying_assignments=sat, distinguishing_sets=distinguishing,
                            min_actions=optimum, cheapest_witnesses=minimizers))
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    examples()
    report = {"examples": "pass", "affine": affine_checks(), "reduction": reduction_checks()}
    serialized = json.dumps(report,indent=2)+"\n"
    print(serialized)
    if args.out:
        args.out.write_text(serialized,encoding="utf-8")
