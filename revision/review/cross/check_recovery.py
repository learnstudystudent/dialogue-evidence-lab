"""Independent exact oracle for recover.py. Run directly, without fitting a model."""
from fractions import Fraction
from itertools import combinations, product
from random import Random
import json

if __package__:
    from .recover import recover, known_order_optimum
else:
    from recover import recover, known_order_optimum


def simulate(a, order, cmd):
    # Solve original structural equations directly. Not used by the learner.
    y = [0] * len(order)
    for j in order:
        y[j] = cmd[j] if j in cmd else sum(a[i][j]*y[i] for i in order)
    return y


def verify(a, order, ts, k, known, tight=False):
    n = len(order)
    calls = set()

    def oracle(cmd):
        key = tuple(sorted(cmd.items()))
        if key in calls or len(cmd) > k or sorted(cmd.values()) != [0]*(len(cmd)-1)+[1]:
            raise AssertionError(cmd)
        calls.add(key)
        result = simulate(a, order, cmd)
        return {t: result[t] for t in ts}

    r = recover(n, ts, k, oracle, known_order=known)
    if r.calls != len(calls) or r.peak_width != max(map(len, calls), default=0):
        raise AssertionError("query accounting")
    h = [simulate(a, order, {i: 1}) for i in range(n)]
    visible = set(ts)
    for _ in range(1, k):
        visible = {i for i in range(n) if any(h[i][j] for j in visible)}
    expected = {j: tuple(h[i][j] for i in range(n)) for j in visible}
    bound = known_order_optimum(n, ts, k) if known else (
        n - int(len(ts) == 1) + (n-len(ts))*max(0, n-2)*int(k >= 2))
    if r.columns != expected or r.calls > bound or (tight and r.calls != bound):
        raise AssertionError((ts, k, a, known, expected, r, bound))
    return r.calls


def pulse_lower_bound(n, ts):
    """An adversarial family for two-field, one-pulse probes without an order."""
    t = ts[-1]
    hidden = tuple(i for i in range(n) if i not in ts)
    fields = tuple(range(n))
    standard = tuple(i for i in fields if i != t) + (t,)
    baseline = [[int(i in hidden and j == t) for j in fields] for i in fields]
    verify(baseline, standard, ts, 2, False, tight=True)
    probes = [{i: 1} for i in fields] + [
        {i: 1, j: 0} for i in fields for j in fields if i != j]

    def answer(a, order, query):
        row = simulate(a, order, query)
        return tuple(row[v] for v in ts)

    truth = [answer(baseline, standard, p) for p in probes]
    disjoint = set()
    alternatives = 0

    def compare(a, order):
        nonlocal alternatives
        # Each alternative differs on a disjoint, nonempty set of probes.
        diff = {r for r, p in enumerate(probes) if answer(a, order, p) != truth[r]}
        if not diff or disjoint & diff or any(
                a[i][j] and order.index(i) >= order.index(j) for i in fields for j in fields):
            raise AssertionError((n, ts, a, order, diff, disjoint))
        disjoint.update(diff)
        alternatives += 1

    for i in fields:
        if i == t:
            if len(ts) > 1:
                # H[t,s] = 1, but H[hidden,s] remains 0.
                s = ts[0]
                b = [row[:] for row in baseline]
                b[t][s] = 1
                for j in hidden:
                    b[j][s] = -1
                compare(b, tuple(v for v in standard if v != s) + (s,))
            continue
        order = (i,) + tuple(v for v in standard if v != i)
        others = [j for j in hidden if j != i]
        for j in others:
            b = [row[:] for row in baseline]
            b[i][j] = 1
            b[i][t] -= 1
            compare(b, order)
        b = [row[:] for row in baseline]
        b[i][t] += 1 - len(others)
        for j in others:
            b[i][j] = 1
        compare(b, order)
    if alternatives != n - int(len(ts) == 1) + len(hidden)*(n-2):
        raise AssertionError((n, ts, alternatives))
    return alternatives


def check():
    checks = dict(known=0, unknown=0, dense_bound=0, rational=0, cancellation=0,
                  pulse_families=0, adversarial_alternatives=0)
    rng = Random(185)
    for n in range(1, 5):
        order = tuple(range(n))
        pairs = list(combinations(order, 2))
        targets = [t for nt in range(1, n+1) for t in combinations(order, nt)]
        for vals in product((-1, 0, 1), repeat=len(pairs)):
            a = [[0]*n for _ in order]
            for (i, j), v in zip(pairs, vals):
                a[i][j] = v
            for ts in targets:
                for k in range(1, n+1):
                    for known in (True, False):
                        verify(a, order, ts, k, known)
                        checks["known" if known else "unknown"] += 1
        # Complete graphs on selected non-target columns and the final output,
        # and no edges into earlier targets.
        for ts in targets:
            a = [[int(i < j <= max(ts) and (j not in ts or j == max(ts)))
                  for j in order] for i in order]
            for k in range(1, n+1):
                verify(a, order, ts, k, True, tight=True)
                checks["dense_bound"] += 1
    for n in range(3, 13):
        order = list(range(n))
        # H has nonzero entries only on the diagonal and first superdiagonal.
        a = [[(-1)**(j-i-1) if i < j else 0 for j in order] for i in order]
        for k in range(1, n+1):
            for known in (True, False):
                verify(a, order, (n-1,), k, known)
                checks["cancellation"] += 1
        for _ in range(12):
            order = list(range(n))
            rng.shuffle(order)
            a = [[0]*n for _ in order]
            for i, j in combinations(order, 2):
                a[i][j] = Fraction(rng.randrange(-3, 4), rng.randrange(1, 5))
            ts = tuple(rng.sample(order, rng.randint(1, n)))
            verify(a, order, ts, rng.randint(1, n), False)
            checks["rational"] += 1
    for n in range(2, 10):
        for size in range(1, n+1):
            checks["adversarial_alternatives"] += pulse_lower_bound(n, tuple(range(size)))
            checks["pulse_families"] += 1
    return checks


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
