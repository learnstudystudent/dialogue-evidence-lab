"""Verify set-valued answers by replaying all compatible uncompressed histories."""
import argparse
import itertools as it
import json
from collections import Counter, defaultdict
from pathlib import Path

from engine import clarify, compile_plan
from .exhaustive import forests, require, simulate


def enumerate_answers(c, tgt):
    out = set()
    require(all(len(q.deltas) > 1 for q in c.questions), c)
    for choices in it.product(*(q.deltas for q in c.questions)):
        r = c.resolve(choices)
        require(set(r) == set(tgt), r, tgt)
        out.add(tuple(r[v] for v in tgt))
    require(len(out) == c.count, out, c.count)
    return out


def audit():
    n = 4
    names = ('a', 'b', 'c', 'd')
    base = dict(zip(names, (40, 20, 20, 30)))
    edits = [{u: base[u] + d for u, d in zip(names, vector) if d is not None}
             for vector in it.product((None, -1, 0, 1), repeat=n)]
    rows = []
    for parent, order in forests(names):
        one = [simulate(base, parent, order, {u: base[u]+1}) for u in names]
        truth = [simulate(base, parent, order, e) for e in edits]
        rows.append((parent, one, truth))
    results = Counter()
    for m in range(n+1):
        for targets in it.combinations(names, m):
            groups = defaultdict(list)
            for p, one, truth in rows:
                # Behavioral grouping by actual singleton probes. No parent signature used.
                key = tuple(row[t] for row in one for t in targets)
                groups[key].append((p, truth))
            for histories in groups.values():
                plan = compile_plan(base, histories[0][0], targets, 1)
                for j, update in enumerate(edits):
                    wanted = {tuple(truth[j][t] for t in targets) for _, truth in histories}
                    answer = clarify(plan, update)
                    actual = enumerate_answers(answer, targets)
                    require(actual == wanted, plan, update, wanted, actual)
                    certain = {t: next(iter(wanted))[i] for i, t in enumerate(targets)
                               if len({v[i] for v in wanted}) == 1}
                    require(answer.certain == certain, answer, certain)
                    results[len(wanted)] += 1
    # Two uncertain blocks, two outputs attached to one block: four choices, not eight.
    base = dict.fromkeys("abcdefg", 0)
    parents = dict(b="a", c="b", d="b", f="e", g="f")
    plan = compile_plan(base, parents, ["c", "d", "g"], 1)
    c = clarify(plan, dict(a=0, b=1, e=2, f=3))
    require(enumerate_answers(c, ["c", "d", "g"]) ==
            {(x, x, y) for x in (0, 1) for y in (2, 3)}, c)
    return dict(fields=n, edits=len(edits), forecasts=sum(results.values()),
                counts_by_number_of_possible_vectors=dict(sorted(results.items())),
                seven_field_shared_outputs_and_independent_blocks="PASS")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--out", type=Path)
    args = cli.parse_args()
    s = json.dumps(audit(), indent=2)
    if args.out:
        args.out.write_text(s+"\n", encoding="utf-8")
    print(s)
