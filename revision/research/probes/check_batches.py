"""Independent small instances for the batch lower/upper bounds. No external packages."""
from itertools import combinations, product
from fractions import Fraction
from math import comb
from random import Random
import json
from pathlib import Path
import argparse

if __package__:
    from .batches import learn_pivots, learn_two_inputs
else:
    from batches import learn_pivots, learn_two_inputs


def require(test, *context):
    if not test:
        raise AssertionError(context)


def pairs(m):
    return list(combinations(range(m), 2))


def first_batch_adversary():
    # Representative row spaces: empty, each axis, a signed mixture, full.
    rowsets = ((), ((1,0),), ((0,-2),), ((2,-3),(-4,6)), ((0,1),(1,0)))
    count = sources = swaps = 0
    for m in range(1, 5):
        edges = pairs(m)
        for types in product(range(5), repeat=len(edges)):
            count += 1

            def coefficients(order):
                loss = {}
                for (i,j), k in zip(edges,types):
                    if k == 3:
                        if order.index(i) < order.index(j):
                            loss[i,j] = Fraction(1,2)
                        else:
                            loss[j,i] = Fraction(-1,3)
                return loss

            def reply(loss, cmd, i, j):
                x,y = cmd
                return x*loss.get((i,j),0)+y*loss.get((j,i),0)

            # Any individual input can be the first element for the same first batch.
            for v in range(m):
                top = [v]+[r for r in range(m) if r != v]
                loss = coefficients(top)
                require(all(j != v for i,j in loss), m, types, v)
                for (i,j), k in zip(edges,types):
                    got = [reply(loss,c,i,j) for c in rowsets[k]]
                    require(got == ([1,-2] if k == 3 else [0]*len(rowsets[k])), m, types, v)
                sources += 1
            for (i,j), k in zip(edges,types):
                if k == 4:
                    continue
                rest = [r for r in range(m) if r != i and r != j]
                left, right = coefficients([i,j]+rest), coefficients([j,i]+rest)
                if k == 0:
                    # For rank 0 first batch, try all possible final rank-1 types.
                    tests = (1,2,3)
                else:
                    tests = (k,)
                for final in tests:
                    a, b = dict(left), dict(right)
                    if final == 1:
                        b[j,i] = 1
                    if final == 2:
                        a[i,j] = 1
                    if final == 3:
                        a[i,j], b[j,i] = Fraction(1,2), Fraction(-1,3)
                    require(a != b, m, types, i,j)
                    require(all(a.get((u,v),0) == b.get((u,v),0)
                                for u,v in (a.keys() | b.keys()) if {u,v} != {i,j}))
                    for cmd in rowsets[final]:
                        require(reply(a,cmd,i,j) == reply(b,cmd,i,j), m, types, i,j)
                    swaps += 1
    return dict(first_rowspace_patterns=count, possible_sources=sources, adjacent_swaps=swaps)


def bipartite_checks():
    """Check the hard finite distribution independently, for each possible first-batch row type."""
    checked = models = 0
    for m in range(3, 11):
        n = (m+1)//2
        counts = {e:[0,0,0,0,0] for e in pairs(m)}
        splits = list(combinations(range(m),n))
        for left in splits:
            models += 1
            # For this graph, after deleting a single edge its two endpoints
            # are incomparable. Thus reversal/adding either direction is legal.
            graph = {(u,v) for u in left for v in range(m) if v not in left}
            for (i,j), row in counts.items():
                forward, backwards = (i,j) in graph, (j,i) in graph
                other = graph - {(i,j),(j,i)}
                require(not any(((i,z) in other and (z,j) in other)
                                or ((j,z) in other and (z,i) in other)
                                for z in range(m)))
                # rank 0, rank 2, mixed direction, and the two possible single axes
                for index, q in enumerate([2,2,1+int(forward or backwards),
                                             2-int(forward),2-int(backwards)]):
                    row[index] += q
                checked += 1
        goal = Fraction(n*(m-n), comb(m,2))+1
        require(all(Fraction(min(row),len(splits)) == goal for row in counts.values()))
        require(goal*comb(m,2)+n == comb(m,2)+(m+1)**2//4)
    return dict(two_batch_hard_models=models, two_batch_hard_pairs=checked)


def triangle_checks():
    # Every fixed acyclic orientation has a topological order. Label by that order.
    graphs = arrangements = 0
    for m in range(2,7):
        edges = pairs(m)
        # Different relabelings affect the matching partition. Two suffice for tests.
        for flags in range(1<<len(edges)):
            g = set(e for k,e in enumerate(edges) if flags>>k & 1)
            graphs += 1
            triangles = [(i,j,k) for i,j,k in combinations(range(m),3)
                         if {(i,j),(i,k),(j,k)} <= g]
            e, t = len(g), len(triangles)
            require(3*m*t >= 4*e*e-m*m*e, m,g)
            require(4*m*e <= m**3+12*t,m,g)
            for names in [list(range(m)), list(range(0,m,2))+list(range(1,m,2))]:
                edges_used = {}
                for i,j,k in triangles:
                    color = (names[i]+names[k]) % m
                    for path_edge in ((i,j),(j,k)):
                        key = (color,path_edge)
                        edges_used[key] = edges_used.get(key,0)+1
                        require(edges_used[key] <= 2, m,g)
                arrangements += 1
    return dict(ordered_graphs=graphs, matching_layouts=arrangements)


def structural(m, order, direct, pivotlist):
    # Re-solve the structural equations separately for every intervention.
    def oracle(cmd):
        x = [0]*(m+1)
        for j in order:
            if j in cmd:
                x[j] = cmd[j]
            else:
                x[j] = sum(x[i]*direct.get((i,j),0) for i in order)
        return x[m]

    history = []
    def ask(batch):
        history.append(batch)
        return [oracle(cmd) for cmd in batch]
    model = learn_pivots(m, ask, pivots=pivotlist)
    require(len(history) <= 2, m,history)
    require(model.calls <= m*m, m,history)
    all_queries = [tuple(sorted(c.items())) for batch in history for c in batch]
    require(len(all_queries) == len(set(all_queries)) == model.calls)
    stars = set(pivotlist)
    require(len(history[0]) == m+2*comb(m,2)-comb(m-len(stars),2),m,history)
    for i in range(m):
        require(model.apply({i:1}) == oracle({i:1}), m,order,direct)
    for i,j in pairs(m):
        for x,y in ((1,0),(0,1),(-2,Fraction(3,2))):
            cmd = {i:x,j:y}
            require(model.apply(cmd) == oracle(cmd), m, order, direct, cmd)
    return model.calls


def two_input_checks():
    models = 0
    for a,b,left,right in product((-1,0,1), repeat=4):
        if (left and not b) or (right and not a) or (left and right):
            continue

        def ask(cmd):
            x,y = cmd.get(0,0),cmd.get(1,0)
            base = a*x+b*y
            return base-x*left-y*right if len(cmd) == 2 else base

        costs = []
        for pair in ((1,1),(1,0),(0,1)):
            model = learn_two_inputs(lambda batch: list(map(ask,batch)), first_pair=pair)
            require(model.singles == (a,b) and model.losses == ((0,left),(right,0)))
            costs.append(model.calls)
        require(sorted(costs) == [3,4,4])
        models += 1
    return dict(two_input_models=models, two_input_runs=3*models)


def learner_checks():
    exhaustive = sampled = 0
    for m in range(1,4):
        order = tuple(range(m+1))
        for weights in product((-1,0,1), repeat=comb(m+1,2)):
            direct = dict(zip(combinations(order,2),weights))
            for mask in range(1<<m):
                pivots = [v for v in range(m) if mask >> v & 1]
                structural(m, order, direct, pivots)
                exhaustive += 1
    rng = Random(409)
    for m in (4, 6, 10, 15):
        for _ in range(16):
            order = list(range(m+1))
            rng.shuffle(order)
            direct = {(i,j):Fraction(rng.randint(-3,3),rng.randint(1,3))
                      for i,j in combinations(order,2)}
            pivots = [rng.randrange(m) for j in range(5)]
            structural(m,order,direct,pivots)
            sampled += 1
    require(structural(3, [0,1,2,3], {(0,1):2,(1,2):3,(0,3):1,(1,3):1,(2,3):1},[1]) == 8)
    return dict(ternary_dag_pivot_runs=exhaustive, shuffled_rational_runs=sampled, example_calls=8)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    report = {**first_batch_adversary(), **triangle_checks(), **learner_checks(),
              **bipartite_checks(), **two_input_checks()}
    text = json.dumps(report, indent=2)+"\n"
    print(text)
    if args.out:
        args.out.write_text(text, encoding="utf8")
