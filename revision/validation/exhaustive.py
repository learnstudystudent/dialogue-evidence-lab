"""Audit behavior, serialization, counts and optional enumerative code independently.

The oracle solves simultaneous difference equations in topological order.
It never asks the candidate implementation for an ancestor path or a signature.
"""

import argparse
import itertools as it
import json
from pathlib import Path

from engine import Plan, compile_plan
from theory.counts import count_states, min_bits


def forests(names):
    choices = [[None, *(b for b in names if a != b)] for a in names]
    for parents in it.product(*choices):
        parent = dict(zip(names, parents))
        order = []
        left = set(names)
        while left:
            ready = [u for u in names if u in left and parent[u] not in left]
            if not ready:
                break
            left.difference_update(ready)
            order.extend(ready)
        if not left:
            yield parent, order


def simulate(values, parent, order, update):
    result = {}
    for u in order:
        p = parent[u]
        if u in update:
            result[u] = update[u]
        elif p is None:
            result[u] = values[u]
        else:
            result[u] = result[p] + (values[u] - values[p])
    return result


def probes(values):
    yield {}
    for i, u in enumerate(values):
        yield {u: values[u] + i + 1}
    # Every pair gets changes of opposite sign, and each possible zero override.
    for u, v in it.combinations(values, 2):
        for a, b in ((1, -1), (0, 1), (1, 0)):
            yield {u: values[u] + a, v: values[v] + b}


def require(ok, *facts):
    if not ok:
        raise AssertionError(facts)


def audit(limit, codec):
    if codec:
        from theory.codec import rank_state, unrank_state
    report = dict(max_fields=limit, codec=codec, forests=0, plans=0,
                  applications=0, encoded_distinct_states=0, counts=[])
    for n in range(1, limit + 1):
        names = tuple('f' + str(i) for i in range(n))
        # Duplicate values, signed values and zero must not be exceptional.
        values = {u: (i % 3 - 1) * 15 for i, u in enumerate(names)}
        edits = list(probes(values))
        cases = [(p, [simulate(values, p, order, e) for e in edits])
                 for p, order in forests(names)]
        require(len(cases) == (n + 1) ** (n - 1), n, len(cases))
        report['forests'] += len(cases)
        for t in range(n + 1):
            for k in (1, 2):
                num = count_states(n, t, k)
                bits = min_bits(n, t, k)
                require(bits == (num - 1).bit_length(), n, t, k, num, bits)
                for targets in it.combinations(names, t):
                    by_behavior, by_json, by_id = {}, {}, set()
                    length = (n + 1 if k == 1 else len(edits))
                    for parent, outputs in cases:
                        plan = compile_plan(values, parent, targets, k)
                        payload = plan.to_json()
                        decoded = Plan.from_json(payload)
                        require(decoded.to_json() == payload, parent, targets, k, 'json')
                        report['plans'] += 1
                        key = tuple(tuple(row[u] for u in targets) for row in outputs[:length])
                        for e, row in zip(edits[:length], outputs):
                            expected = {u: row[u] for u in targets}
                            actual = decoded.apply(e)
                            require(actual == expected, parent, targets, k, e, expected, actual)
                        report['applications'] += length
                        if codec and key not in by_behavior:
                            sig = plan.signature()
                            idx = rank_state(names, targets, k, sig)
                            require(0 <= idx < num and idx not in by_id, idx, num, sig)
                            require(unrank_state(names, targets, k, idx) == sig, idx, sig)
                            by_id.add(idx)
                            report['encoded_distinct_states'] += 1
                        require(by_behavior.setdefault(key, payload) == payload,
                                'unnecessary distinction', n, targets, k, parent)
                        require(by_json.setdefault(payload, key) == key,
                                'collision', n, targets, k, parent)
                    require(len(by_behavior) == len(by_json) == num, n, t, k, num, len(by_json))
                    if codec:
                        require(len(by_id) == num, n, t, k, len(by_id))
                report['counts'].append(dict(n=n, t=t, k=k, states=num, bits=bits))
    return report


if __name__ == '__main__':
    cli = argparse.ArgumentParser()
    cli.add_argument('--max-fields', type=int, choices=range(1, 7), default=5)
    cli.add_argument('--codec', action='store_true')
    cli.add_argument('--out', type=Path)
    args = cli.parse_args()
    r = audit(args.max_fields, args.codec)
    if args.out:
        args.out.write_text(json.dumps(r, indent=2) + '\n', encoding='utf-8')
    print({k: v for k, v in r.items() if k != 'counts'})
