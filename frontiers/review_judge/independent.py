"""Independent verification of the judging bounds, without corpus or sibling imports."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
import sys

import numpy as np
import scipy
from scipy.optimize import linprog


def continuous_lp():
    # u[o,x,3,k] is the probability of stopping at first symbol x,
    # orientation o, and emitting k. u[o,x,y,k] with y<3 is the joint
    # probability of querying and emitting k when the hidden verdict is y.
    # The probability of querying cannot depend on y.
    shape = (2, 3, 4, 3)
    constraints = []
    for o, x, j in product(range(2), range(3), range(3)):
        a = np.zeros(shape)
        a[o, x, 3] = a[o, x, j] = 1
        constraints.append(a.ravel())
    normalizers = [1.] * len(constraints)
    for x, y, k in product(range(3), repeat=3):
        a = np.zeros(shape)
        a[0, x, (3, y), k] = .5
        a[1, y, (3, x), k] = .5
        constraints.append(a.ravel())
    rng = np.random.default_rng(77)
    checks = 0
    for rep in range(32):
        f = np.zeros((3, 3, 3))
        for i in range(3):
            f[i, i, i] = 1
        for i, j in combinations(range(3), 2):
            f[i, j] = f[j, i] = (rng.dirichlet([1, 1, 1]) if rep % 2 else
                                 rng.multinomial(4, [.3, .3, .4]) / 4)
        for o, x in product(range(2), range(3)):
            c = np.zeros(shape)
            c[o, x, 3] = -1  # maximize stop probability for this orientation and symbol
            sol = linprog(c.ravel(), A_eq=constraints, b_eq=normalizers + list(f.ravel()),
                          bounds=(0, 1), method="highs")
            expected = min(1., min(2 * f[x, :, x]))
            assert sol.success and abs(-sol.fun - expected) < 1e-8, (rep, o, x, sol)
            checks += 1
    return checks


def adaptive_dp():
    checks = 0
    for n in range(1, 5):
        batch = defaultdict(lambda: defaultdict(list))
        # Uniform over full ordered tables, conditional on four type counts.
        # Swapping either column independently per item is a bijection, so
        # this is the same posterior experiment at every first-order vector.
        for ordered in product(product(range(3), repeat=2), repeat=n):
            x = tuple(a for a, b in ordered)
            y = tuple(b for a, b in ordered)
            d = sum(a == b == 2 for a, b in ordered)
            m = sum((a == 2) != (b == 2) for a, b in ordered)
            v = sum(a == b and a != 2 for a, b in ordered)
            o = n - d - m - v
            batch[d, m, v, o][x].append(y)

        for (d, m, v, o), obs in batch.items():
            nc = sum(map(len, obs.values()))
            for strict in (True, False):
                losses = [0] * (n + 1)
                for x, pool in obs.items():
                    @lru_cache(None)
                    def best(worlds, remaining, budget):
                        # Count forced errors on deterministic targets only.
                        # More queries cannot hurt, so exhaust the available budget.
                        if budget == 0:
                            return sum(sum((x[j] == 2 if strict else x[j] != 2)
                                           and x[j] != y[j] for j in remaining)
                                       for y in worlds)
                        # Each query branches on the full ternary second verdict.
                        return min(sum(best(filtered, tuple(q for q in remaining if q != k),
                                            budget - 1)
                                       for z in range(3)
                                       if (filtered := tuple(y for y in worlds if y[k] == z)))
                                   for k in remaining)

                    for b in range(n + 1):
                        losses[b] += best(tuple(pool), tuple(range(n)), b)
                    best.cache_clear()
                for b in range(n + 1):
                    formula = Fraction()
                    for k in range(m + 1):
                        count = d + k if strict else v + o + k
                        special = k if strict else o + k
                        formula += Fraction(comb(m, k) * special * max(count - b, 0),
                                            max(count, 1) * (2 ** m))
                    assert formula == Fraction(losses[b], nc), (n, b, d, m, v, o, strict)
                    checks += 1
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    record = {
        "environment": {"python": sys.version.split()[0], "numpy": np.__version__,
                        "scipy": scipy.__version__},
        "checks": {"continuous_lp_orientation_symbol": continuous_lp(),
                   "complete_verdict_posterior_dp": adaptive_dp()},
    }
    path = Path(__file__).with_name("checks.json")
    if "--save" in sys.argv:
        path.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    if path.exists():
        assert json.loads(path.read_text(encoding="utf-8"))["checks"] == record["checks"]
    print(json.dumps(record, indent=2))
