"""Sequential pinning tested against a physical graph with incoming edges removed."""
import argparse
from itertools import combinations, product
import json
from pathlib import Path
from engine import compile_plan
from .exhaustive import forests, simulate, require


def visible_outcomes(parent, order, base, trace):
    # At each step, cut the edited field's incoming edge. Propagate the
    # remaining original offsets using the previous live values, not the pins.
    p = dict(parent)
    now = dict(base)
    for u, absolute in trace:
        p[u] = None
        now = simulate(now, p, order, {u: absolute})
    return now


def worst_options(n, t, budget):
    if t == 0:
        return 1
    q = min(n - t, budget)
    best = 1
    for b in range(1, min(t, q // 2) + 1):
        a, r = divmod(q, b)
        best = max(best, a ** (b-r) * (a+1) ** r)
    return best


def audit():
    checks = bounds = 0
    for n in range(1, 6):
        fields = tuple("abcde"[:n])
        base = {u: i*30 for i, u in enumerate(fields)}
        rows = list(forests(fields))
        for t in range(n+1):
            targets = fields[:t]
            classes = {}
            for p, order in rows:
                plan = compile_plan(base, p, targets, 1)
                classes.setdefault(plan.to_json(), []).append((p, order))
                if n <= 4:
                    full = compile_plan(base, p, targets, n)
                    for u, v, w in product(fields, repeat=3):
                        trace = [(u, base[u]+10), (v, base[v]), (w, base[w]-9)]
                        live = visible_outcomes(p, order, base, trace)
                        require(full.apply(dict(trace)) == {x:live[x] for x in targets},
                                p, trace, targets)
                        checks += 1
            # Different shifts on every edited field maximize local diversity.
            best = 1
            for k in range(1, n+1):
                for subset in combinations(fields, k):
                    edit = {u: base[u]+i+1 for i, u in enumerate(subset)}
                    for group in classes.values():
                        if len(group) <= best:
                            continue
                        outcomes = set()
                        for p, order in group:
                            actual = simulate(base, p, order, edit)
                            outcomes.add(tuple(actual[u] for u in targets))
                        best = max(best, len(outcomes))
                require(best == worst_options(n,t,k), n, t, k, best)
                bounds += 1
    return dict(three_turn_sequences=checks, max_fields_sequence=4,
                worst_case_bounds=bounds, max_fields_bounds=5)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--out", type=Path)
    args = cli.parse_args()
    s = json.dumps(audit(), indent=2)
    if args.out:
        args.out.write_text(s+"\n", encoding="utf-8")
    print(s)
