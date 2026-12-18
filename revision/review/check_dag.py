"""Exact finite checks for DAG_EXTENSION.md. Python 3.10+, no packages."""
import argparse
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, prod


def layer_options(layer, suffix, q):
    """Ways a source may point at a suffix with fixed distance layers."""
    if layer == 0:
        return q ** sum(suffix[:-1])
    if layer == len(suffix) - 1:
        return q ** suffix[-2]
    return (q ** suffix[layer - 1] - 1) * q ** sum(suffix[layer:-1])


@lru_cache(None)
def count_layers(c, q):
    """Inclusion-exclusion over nonempty subsets of sources, for fixed layers."""
    if sum(c) == 0:
        return 1
    if any(c[r] and not c[r-1] for r in range(1, len(c) - 1)):
        return 0
    result = 0
    for s in product(*(range(v + 1) for v in c)):
        if not sum(s):
            continue
        rem = tuple(v - a for v, a in zip(c, s))
        ways = prod(comb(v, a) * layer_options(r, rem, q) ** a
                    for r, (v, a) in enumerate(zip(c, s)))
        if ways:
            sign = 1 if sum(s) % 2 else -1
            result += sign * ways * count_layers(rem, q)
    return result


def compositions(total, parts):
    if parts == 1:
        yield (total,)
    else:
        for m in range(total + 1):
            for rest in compositions(total - m, parts - 1):
                yield (m,) + rest


@lru_cache(None)
def count_any_order(n, t, k, q):
    """n labelled fields, a specific set of t outputs, arbitrary DAG order."""
    if not (1 <= t <= n and k >= 1 and q >= 2):
        raise ValueError("need n >= t >= 1, k >= 1, q >= 2")
    total = 0
    for rest in compositions(n - t, min(n, k)):
        assignments = factorial(n - t) // prod(factorial(v) for v in rest)
        total += assignments * count_layers((t,) + rest, q)
    return total


def count_fixed_order(n, targets, k, q):
    """Known increasing topological order 0..n-1."""
    states = {(0,) * (k + 1): 1}
    for i in reversed(range(n)):
        nxt = {}
        layers = (0,) if i in targets else range(1, k + 1)
        for c, count in states.items():
            for r in layers:
                ways = layer_options(r, c, q)
                if ways:
                    inc = c[:r] + (c[r] + 1,) + c[r + 1:]
                    nxt[inc] = nxt.get(inc, 0) + count * ways
        states = nxt
    return sum(states.values())


def graph_stream(n, values):
    """Enumerate possible support/orientation/weight choices; discard cycles."""
    pairs = tuple(combinations(range(n), 2))
    options = [(0, 0)] + [(a, 0) for a in values] + [(0, a) for a in values]
    for edges in product(options, repeat=len(pairs)):
        g = [[0] * n for _ in range(n)]
        for (i, j), (a, b) in zip(pairs, edges):
            g[i][j], g[j][i] = a, b
        order = []
        left = set(range(n))
        while left:
            source = next((j for j in sorted(left) if not any(g[i][j] for i in left)), None)
            if source is None:
                break
            left.remove(source)
            order.append(source)
        if not left:
            yield g, order


def direct_from_total(g, order):
    """Given g=H-I, back out A from H=I+AH in topological order."""
    n = len(order)
    a = [[0] * n for _ in range(n)]
    for i in order:
        for j in order:
            a[i][j] = g[i][j] - sum(a[i][z] * g[z][j] for z in order)
    return a


def execute(a, order, forced, source):
    """Independent structural oracle. One forced shift is +1, others are 0."""
    x = [0] * len(order)
    for j in order:
        if j in forced:
            x[j] = int(j == source)
        else:
            x[j] = sum(x[i] * a[i][j] for i in order)
    return x


def prepare(a, order):
    """Record all oracle coefficient vectors at budgets 1..n."""
    n = len(order)
    fields = range(n)
    prefix = [[] for _ in fields]
    answers = []
    for k in range(1, n + 1):
        for forced in combinations(fields, k):
            for source in forced:
                response = execute(a, order, forced, source)
                for j in fields:
                    prefix[j].append(response[j])
        answers.append(tuple(tuple(row) for row in prefix))
    # answers[0][j] is column j of the total effect matrix H.
    return answers


def check_small(n, q):
    models = []
    graph_count = 0
    for g, order in graph_stream(n, (1,) if q == 2 else (-1, 1)):
        projected = prepare(direct_from_total(g, order), order)
        expected = tuple(tuple(g[i][j] + int(i == j) for i in range(n)) for j in range(n))
        if projected[0] != expected:
            raise AssertionError(("matrix conversion", g))
        graph_count += 1
        models.append((projected, True, order == list(range(n))))
        # Different family: A itself has entries in the finite alphabet.
        # Check equivalence also across both families; count only the first.
        models.append((prepare(g, order), False, False))
    tests = 0
    for t in range(1, n + 1):
        for targets in combinations(range(n), t):
            active = [set(targets) for _ in models]
            for k in range(1, n + 1):
                by_state, by_answer, all_dags, ordered_dags = {}, {}, set(), set()
                for idx, (oracle, finite_h, ordered) in enumerate(models):
                    cols = oracle[0]
                    state = tuple((j, cols[j]) for j in sorted(active[idx]))
                    answer = tuple(oracle[k-1][j] for j in targets)
                    if by_state.setdefault(state, answer) != answer:
                        raise AssertionError(("sufficiency", n, q, targets, k, state))
                    if by_answer.setdefault(answer, state) != state:
                        raise AssertionError(("necessity", n, q, targets, k, state))
                    if finite_h:
                        all_dags.add(state)
                        if ordered:
                            ordered_dags.add(state)
                    active[idx] = {i for j in active[idx] for i, v in enumerate(cols[j]) if v}
                predicted = count_any_order(n, t, k, q), count_fixed_order(n, targets, k, q)
                actual = len(all_dags), len(ordered_dags)
                if actual != predicted:
                    raise AssertionError(("count", n, q, targets, k, actual, predicted))
                if n > 1:
                    width = min(n - 1, n - t + 1)
                    saturated = len(all_dags) == count_any_order(n, t, n, q)
                    if saturated != (k >= width):
                        raise AssertionError(("saturation", n, q, targets, k))
                tests += 1
    print(f"n={n} q={q} DAGs_per_family={graph_count} target_budget_pairs={tests} OK")
    return tests


def check_separation(n):
    order = list(range(n))
    g = [[int(j == i + 1) for j in order] for i in order]
    a = direct_from_total(g, order)
    g[0][1] = 0
    b = direct_from_total(g, order)
    left, right = prepare(a, order), prepare(b, order)
    if left[n-3][-1] != right[n-3][-1] or left[n-2][-1] == right[n-2][-1]:
        raise AssertionError(("separation", n))
    witness = tuple(range(n-1))
    pair = execute(a, order, witness, 0)[-1], execute(b, order, witness, 0)[-1]
    if pair != ((-1) ** (n-2), 0):
        raise AssertionError(("witness", n, pair))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=4, choices=(1, 2, 3, 4))
    args = parser.parse_args()
    tests = sum(check_small(n, q) for n in range(1, args.max_n + 1) for q in (2, 3))
    for n in range(3, 11):
        check_separation(n)
    print(f"PASS: {tests} target/budget/alphabet cases, two families, separation n=3..10")
    for n in (3, 4, 5, 6):
        print(f"q=3 n={n} t=1 arbitrary order counts="
              f"{[count_any_order(n, 1, k, 3) for k in range(1, n+1)]}")
