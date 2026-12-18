"""Cross-check the two actual hard-pin families against the public engine."""
import json
import sys
from pathlib import Path
from check import analyze, reverse, nodes, subsets, tau, star, hub
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from engine.marked import dialogue_catalogue
from engine.compressed import compressed_confirmations, verify_exact


def system(graph):
    start, end, arcs = graph
    values, parents, private, shared = {}, {}, {}, {}
    def put(label, pre, pin, action):
        q, x, d = ["%s_%s" % (s, label) for s in "qxd"]
        values.update({q: 0, x: 0, d: 0})
        parents.update({q: dict.fromkeys(pre, 1), x: {q: -1}, d: {x: 1, q: 1}})
        action[x] = {pin: int(action is private)}
        return d
    for i, s in enumerate(start):
        prev = []
        for (a, b), length in arcs.items():
            if b != i:
                continue
            vertex = f"d_{a}"
            for r in range(length):
                vertex = put(f"{a}_{b}_{r}", [vertex], 0, shared)
            prev.append(vertex)
        put(str(i), prev, int(s == 0), private)
    values["target"] = 0
    parents["target"] = {f"d_{i}": 1 for i, d in enumerate(end) if d == 0}
    return dialogue_catalogue(values, parents, {}, ["target"], private, shared)


def audit():
    rows = []
    for family in (star, hub):
        for m in (2, 3, 4):
            graph, k = family(m)
            active, _, closure, cc, paths = analyze(graph, k)
            rv, _, rc, rg, _ = analyze(reverse(graph), k)
            cat = system(graph)
            w = [2] * len(graph[0])
            if family is hub:
                w[m+2] = 10 * len(w)
                w[m+1] = 1
            costs = {f"x_{i}": c for i, c in enumerate(w)}
            optimum = min(sum(w[i] for i in nodes(d)) for d in subsets(active)
                          if all(d & p for p in paths))
            expect = {"forward": tau(closure, active), "reverse": tau(rc, rv),
                      "cover": min(tau(cc, active), tau(rg, rv))}
            expect["antichain"] = min(expect["forward"], expect["reverse"])
            for strategy, h in expect.items():
                answer = compressed_confirmations(cat, k, costs=costs, variant=strategy, max_exceptions=h)
                assert len(answer.exceptions) == h
                assert answer.cost == optimum and verify_exact(cat, k, answer, costs=costs)
            rows.append(dict(family=family.__name__, m=m, optimum=optimum, variants=expect))
    return rows


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
