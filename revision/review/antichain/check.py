"""Small independent verification, no calls to engine, matching or flow solvers.

python -B review/antichain/check.py
The first family of tests enumerates private-graph paths exactly. The second
executes scalar, acyclic hard-assignment systems implementing concrete examples.
"""
from itertools import combinations, product
from math import inf
from random import Random
import json


def subsets(x):
    m = x
    while m:
        yield m
        m = (m - 1) & x
    yield 0


def mask(nodes):
    return sum(1 << i for i in nodes)


def nodes(bits):
    return [i for i in range(bits.bit_length()) if bits >> i & 1]


def covers(pairs, vertices):
    edge_masks = [mask((a, b)) for a, b in pairs]
    return [m for m in subsets(vertices) if all(m & edge for edge in edge_masks)]


def tau(pairs, vertices):
    return min(m.bit_count() for m in covers(pairs, vertices))


def reverse(graph):
    start, end, arcs = graph
    last = len(start) - 1
    return end[::-1], start[::-1], {(last - j, last - i): w for (i, j), w in arcs.items()}


def analyze(graph, k):
    start, end, arcs = graph
    n = len(start)
    mandatory = mask(i for i in range(n) if start[i] + end[i] <= k)
    active = ((1 << n) - 1) ^ mandatory
    walks = {}
    xi, delta = list(start), list(end)
    for key in subsets(active):
        if not key:
            continue
        seq = nodes(key)
        edges = tuple(zip(seq, seq[1:]))
        length = sum(arcs.get(e, inf) for e in edges)
        if length == inf:
            continue
        i, j = seq[0], seq[-1]
        xi[j] = min(xi[j], start[i] + length)
        delta[i] = min(delta[i], length + end[j])
        walks[key] = (i, j, length, edges)
    bad = {(i, j) for (i, j), w in arcs.items()
           if not (mask((i, j)) & mandatory)
           and xi[i] + w + delta[j] < k and start[j] > 1 + xi[i] + w}
    closure, conflict, feasible = set(), set(), {}
    for key, (i, j, length, edges) in walks.items():
        total = start[i] + length + end[j]
        if total <= k:
            feasible[key] = total
        if edges and all(e in bad for e in edges):
            closure.add((i, j))
            if xi[i] + length + delta[j] < k:
                conflict.add((i, j))
    assert bad <= conflict <= closure
    return active, bad, closure, conflict, feasible


def branch_check(feasible, active, exc, k):
    # Project each real admissible path onto undeleted ordinary sites.
    # Return False if some branch contains a path shorter than k after
    # rejecting pure-exception paths and removing forced singleton sites.
    normal = active ^ exc
    for deleted in subsets(exc):
        remaining = [(x & normal, c) for x, c in feasible.items() if not x & deleted]
        if any(not y for y, _ in remaining):
            continue
        forced = 0
        for y, _ in remaining:
            if y.bit_count() == 1:
                forced |= y
        if any(c < k and not y & forced for y, c in remaining):
            return False
    return True


def exhaustive():
    stats = dict(graph_budgets=0, directions=0, covers=0, raw_min_cover_failures=0,
                 strict_vs_both_ends=0, strict_vs_closure=0, reverse_improves=0)
    def test(graph, k):
        stats["graph_budgets"] += 1
        both = []
        for oriented in (graph, reverse(graph)):
            v, raw, closure, cc, paths = analyze(oriented, k)
            stats["directions"] += 1
            bound = min(len({i for i, _ in raw}), len({j for _, j in raw}))
            h = tau(closure, v)
            valid = covers(cc, v)
            optimum = min(z.bit_count() for z in valid)
            both.append(optimum)
            assert optimum <= h <= bound
            stats["strict_vs_both_ends"] += (h < bound)
            stats["strict_vs_closure"] += (optimum < h)
            for exc in valid:
                assert branch_check(paths, v, exc, k)
                stats["covers"] += 1
            raw_covers = covers(raw, v)
            size = min(y.bit_count() for y in raw_covers)
            if any(z.bit_count() == size and not branch_check(paths, v, z, k)
                   for z in raw_covers):
                stats["raw_min_cover_failures"] += 1
        stats["reverse_improves"] += (both[1] < both[0])
    pairs = tuple(combinations(range(3), 2))
    for ts in product((0, 1, inf), repeat=9):
        graph = (ts[:3], ts[3:6], {e: v for e, v in zip(pairs, ts[6:]) if v != inf})
        for k in (0, 1, 2):
            test(graph, k)
    rng = Random(20327)
    for _ in range(800):
        n = rng.randrange(4, 8)
        vals = (0, 1, 2, inf, inf, inf)
        graph = ([rng.choice(vals) for _ in range(n)], [rng.choice(vals) for _ in range(n)],
                 {p: rng.randrange(3) for p in combinations(range(n), 2) if rng.randrange(2)})
        test(graph, rng.randrange(1, 5))
    return stats


def star(m):
    # Private source 0 and private sink m+1 are hubs; two nontrivial
    # relay paths make the public budget neither zero nor vacuous.
    a, b = 0, m + 1
    n = 2 * m + 2
    first, last = list(range(1, m + 1)), list(range(m + 2, n))
    arcs = {(a, b): 0, (first[0], last[0]): 1, (first[1], last[1]): 2}
    arcs.update({(i, b): 0 for i in first})
    arcs.update({(a, j): 0 for j in last})
    graph = ([0]*(m + 1) + [inf]*(m + 1), [inf]*(m + 1) + [0]*(m + 1), arcs)
    return graph, 1


def hub(m):
    # p=0, i_1..i_m, z=m+1, b=m+2, q=m+3, v_1..v_m.
    b = m + 2
    arcs = {(i, b): w for i, w in enumerate([0] + [1]*m + [2])}
    arcs.update({(b, b + 1 + j): w for j, w in enumerate([0] + [1]*m)})
    graph = ([0]*b + [inf]*(m + 2), [inf]*(b + 1) + [0]*(m + 1), arcs)
    return graph, 2


def hard_pins(graph, k):
    # Every private node and each dedicated public relay has nominal
    # q=sum of earlier d, x=-q, d=x+q. The only available action pins x
    # to 0 or 1. Evaluate all choices directly in topological order.
    start, end, arcs = graph
    n = len(start)
    ops = []
    index = {}
    count = 0
    for i, s in enumerate(start):
        predecessors = []
        for (a, b), w in arcs.items():
            if b != i:
                continue
            prev = index[a]
            for _ in range(w):
                ops.append((n + count, 0, (prev,)))
                count += 1
                prev = len(ops) - 1
            predecessors.append(prev)
        index[i] = len(ops)
        ops.append((i, int(s == 0), predecessors))
    totals = [index[i] for i, t in enumerate(end) if t == 0]
    exact = {}
    tried = 0
    for pub in range(1 << count):
        if pub.bit_count() > k:
            continue
        for private in range(1 << n):
            chosen = private | (pub << n)
            d = []
            for bit, pin, parents in ops:
                q = sum(d[a] for a in parents)
                x = pin if chosen & (1 << bit) else -q
                d.append(x + q)
            observed = sum(d[i] for i in totals)
            if not private:
                assert observed == 0
            if observed:
                exact[private] = min(exact.get(private, inf), pub.bit_count())
            tried += 1
    return exact, tried


def family_checks():
    stats = []
    for family in (star, hub):
        for m in (2, 3):
            graph, k = family(m)
            n = len(graph[0])
            v, raw, closure, cc, paths = analyze(graph, k)
            direct, assignments = hard_pins(graph, k)
            assert len(nodes(v)) == n
            for kept in subsets(v):
                shortest = min((c for key, c in paths.items() if not key & ~kept), default=inf)
                assert direct.get(kept, inf) == shortest
            out = dict(family=family.__name__, m=m, assignments=assignments,
                       raw=tau(raw, v), h=tau(closure, v), kappa=tau(cc, v),
                       tails=len({i for i, _ in raw}), heads=len({j for _, j in raw}))
            rv, _, rc, rg, _ = analyze(reverse(graph), k)
            assert (out["h"], out["kappa"]) == (tau(rc, rv), tau(rg, rv))
            if family is star:
                assert out["h"] == out["kappa"] == 2
                assert out["tails"] == out["heads"] == m + 1
            else:
                b = m + 2
                assert out["raw"] == 1 and out["h"] == m + 2 and out["kappa"] == 3
                assert not branch_check(paths, v, 1 << b, k)
                weights = [2] * n
                weights[b] = 10 * n
                weights[b-1] = 1
                def cut(test):
                    return min(sum(weights[i] for i in nodes(delset))
                               for delset in subsets(v) if not (delset >> b & 1)
                               and all(delset & x for x,c in paths.items() if test(c)))
                costs = [cut(t) for t in (lambda c: True, lambda c: c == k, lambda c: c == 0)]
                assert costs == [2*m+2, 2*m+1, 2]
                out.update(true_cut=costs[0], exact_k_only=costs[1], shortest_only=costs[2])
            stats.append(out)
    return stats


def hardness():
    checked = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for index in range(1 << len(pairs)):
            edges = {pairs[j] for j in nodes(index)}
            arcs = {(i+1, j+1): 1 for i, j in edges}
            arcs.update({(0, j): 0 for j in range(1, n + 2)})
            arcs.update({(j, n+1): 0 for j in range(1, n + 1)})
            graph = ([0] + [inf]*(n+1), [inf]*(n+1) + [0], arcs)
            v, _, _, cc, _ = analyze(graph, 2)
            assert cc == set(arcs)
            assert tau(cc, v) == tau(edges, (1 << n) - 1) + 2
            checked += 1
    return checked


if __name__ == "__main__":
    print(json.dumps(dict(examples=family_checks(), hardness_graphs=hardness(),
                          exhaustive=exhaustive()), indent=2))
