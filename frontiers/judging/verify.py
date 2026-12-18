"""Independent small-state checks. No network, models or stored corpus."""
from itertools import combinations, combinations_with_replacement, product, permutations
import json
from math import comb
from pathlib import Path
import numpy as np

from policy import (apply_reversals, capped_conservative, capped_ties, choose_reversals, fusion,
                    inclusion, minimum_read)


def simplex_units(units):
    return [(a, b, units-a-b) for a in range(units+1) for b in range(units+1-a)]


def half_branches(x):
    """Out of two equally likely atoms, 0/1/2 query the second result."""
    for read in range(3):
        for ys in product(simplex_units(read), repeat=2):
            labels = (i for i in range(3) if i != x)
            output = {}
            for y, counts in zip(labels, ys):
                output[y] = tuple(c + (2-read)*(i == x) for i, c in enumerate(counts))
            yield read, output


def exhaustive_kernels():
    # Separate enumeration of actual half-grid algorithms, independent of the bound.
    edges = ((0, 1), (0, 2), (1, 2))
    found = {}
    branches = [list(half_branches(i)) for i in range(3)]
    count = 0
    for choice in product(*branches):
        kernel = tuple(tuple(a+b for a, b in zip(choice[x][1][y], choice[y][1][x]))
                       for x, y in edges)
        cost = tuple(c for c, _ in choice)
        found.setdefault(kernel, set()).add(cost)
        count += 1
    assert len(found) == 15**3 and count == 46**3
    for rows in product(simplex_units(4), repeat=3):
        f = np.zeros((3, 3, 3))
        for x in range(3):
            f[x, x, x] = 1
        for (x, y), counts in zip(edges, rows):
            f[x, y] = f[y, x] = np.array(counts) / 4
        rates, after = minimum_read(f)
        costs = found[rows]
        assert tuple(rates*2) in costs
        assert tuple(map(min, zip(*costs))) == tuple(rates*2)
        stop = np.diag(1-rates)
        realized = stop[:, None, :] + rates[:, None, None] * after
        assert np.allclose((realized + realized.swapaxes(0, 1)) / 2, f)
    assert np.allclose(minimum_read(fusion(1, 0))[0], [0, 0, 1])
    assert np.allclose(minimum_read(fusion(0, 1))[0], [1, 1, 0])
    assert np.allclose(minimum_read(fusion(1, 1))[0], [1, 1, 1])
    return {"half_grid_algorithms": count, "quarter_grid_kernels": len(found)}


def brute_inclusion(scores, cap, threshold):
    # List every first order and every priority permutation. No top-B probability DP.
    n = len(scores)
    seen = np.zeros((n, 2))
    hit = np.zeros((n, 2))
    for order in product(range(2), repeat=n):
        for perm in permutations(range(n)):
            active = [i for i in perm if scores[i][order[i]] > threshold]
            picked = sorted(active, key=lambda i: -scores[i][order[i]])[:cap]
            for i, j in enumerate(order):
                seen[i, j] += 1
                hit[i, j] += int(i in picked)
    return hit/seen


def exact_inclusion_check():
    checks = 0
    for n in (1, 2, 3, 4):
        # All distinct unordered score-pair multisets (alternating presentation).
        for rows in combinations_with_replacement(list(combinations_with_replacement((-1, 0, 1), 2)), n):
            scores = [row if i % 2 == 0 else row[::-1] for i, row in enumerate(rows)]
            for cap in range(n+1):
                for threshold in (-np.inf, -1):
                    exact = brute_inclusion(scores, cap, threshold)
                    assert np.allclose(exact, inclusion(scores, cap, threshold), rtol=0, atol=1e-12)
                    checks += 1
    return {"priority_caps_checked": checks}


def cap_check():
    checks = 0
    # Enumerate every unordered pattern of two ternary judgments, first order,
    # and uniform subset of eligible items; count disagreements with both full rules.
    rng = np.random.default_rng(7300)
    for n in range(1, 5):
        for batch in combinations_with_replacement(list(combinations_with_replacement(range(3), 2)), n):
            d = batch.count((2, 2))
            u = sum((x == 2) != (y == 2) for x, y in batch)
            o = batch.count((0, 1))
            w = n - d - u - o
            for cap in range(n+1):
                empirical = np.zeros(3)
                conservative = np.zeros(3)
                for choices in product(range(2), repeat=n):
                    first = [xy[z] for xy, z in zip(batch, choices)]
                    other = [xy[1-z] for xy, z in zip(batch, choices)]
                    eligible = [i for i, x in enumerate(first) if x == 2]
                    actual = choose_reversals(first, cap, rng)
                    r = min(cap, len(eligible))
                    assert len(set(actual)) == r and set(actual) <= set(eligible)
                    for ix in combinations(eligible, r):
                        queried = {i: other[i] for i in ix}
                        result = apply_reversals(first, queried)
                        full = [y if x == 2 else x for x, y in zip(first, other)]
                        misses = sum(x != y for x, y in zip(result, full))
                        empirical += np.array([len(ix), misses, len(eligible) > cap])/comb(len(eligible), r)
                    eligible = [i for i, x in enumerate(first) if x != 2]
                    r = min(cap, len(eligible))
                    for ix in combinations(eligible, r):
                        result = [2 if i in ix and x != y else x
                                  for i, (x, y) in enumerate(zip(first, other))]
                        full = [x if x == y else 2 for x, y in zip(first, other)]
                        misses = sum(x != y for x, y in zip(result, full))
                        conservative += np.array([len(ix), misses, len(eligible) > cap])/comb(len(eligible), r)
                assert np.allclose(empirical / (2**n), capped_ties(d, u, cap))
                assert np.allclose(conservative / (2**n), capped_conservative(w, o, u, cap))
                checks += 1
    return {"batch_caps_per_rule": checks, "cap_rules_checked": 2}


def hidden_permutation_check():
    # In a batch with c critical items among e eligible, enumerate all latent masks
    # and all deterministic adaptive query trees up to e=4. A strategy can stop
    # or select any still hidden index, conditional on all outcomes so far.
    checks = trees = 0
    for e in range(1, 5):
        for c in range(e+1):
            masks = tuple(frozenset(z) for z in combinations(range(e), c))

            def losses(active, remaining, budget):
                yield sum(len(mask.intersection(remaining)) for mask in active)
                if budget == 0 or not active:
                    return
                for i in remaining:
                    left = remaining - {i}
                    yes = tuple(mask for mask in active if i in mask)
                    no = tuple(mask for mask in active if i not in mask)
                    for y, z in product(losses(yes, left, budget-1),
                                        losses(no, left, budget-1)):
                        yield y+z

            for cap in range(e+1):
                vals = list(losses(masks, frozenset(range(e)), cap))
                assert min(vals)*e == len(masks)*c*(e-cap)
                trees += len(vals)
                checks += 1
    return {"exchangeability_states": checks, "adaptive_trees_in_states": trees}


def verify():
    return {**exhaustive_kernels(), **cap_check(), **exact_inclusion_check(),
            **hidden_permutation_check()}


def verify_report(path, checks):
    z = json.loads(path.read_text(encoding="utf-8"))
    assert z["checks"] == checks
    panels = [z["primary"]]
    for name in ("repeat", "repeat_identical_visible_prompt"):
        panel = z[name]
        assert panel["paired_keys"] == panel["earliest"]["comparisons"] == panel["later"]["comparisons"]
        panels.extend([panel["earliest"], panel["later"]])
    for c in panels:
        n = c["comparisons"]
        strata = c["strata"]
        assert sum(s["n"] for s in strata.values()) == n
        assert sum(f["test"] for f in c["folds"]) == n
        assert all(f["cap"] == f["test"]//5 for f in c["folds"])
        assert c["budget"] == sum(f["cap"] for f in c["folds"])
        for name, stats in c["strategies"].items():
            weighted = sum(s["n"]*s["accuracy"][name] for s in strata.values())/n
            assert abs(weighted - stats["per_key"]) < 1e-10
            if not name.startswith("all_"):
                assert stats["extra_calls"] <= c["budget"] + 1e-10
        for field, rule in (("marginal_tv_ties_only_vs_all_strict", "strict"),
                            ("marginal_tv_wins_only_vs_conservative", "conservative")):
            loss = 0.
            for f in c["folds"]:
                if rule == "strict":
                    loss += capped_ties(f["double_ties"], f["mixed"], f["cap"])[1]
                else:
                    loss += capped_conservative(f["stable"], f["opposed"], f["mixed"], f["cap"])[1]
            assert abs(loss/n - c[field]) < 1e-10
        for pair, diff in c["differences"].items():
            a, b = pair.split(" - ")
            assert abs(c["strategies"][a]["per_key"]-c["strategies"][b]["per_key"]-
                       diff["delta"]) < 1e-10
    return len(panels)


if __name__ == "__main__":
    checks = verify()
    report = Path(__file__).with_name("results.json")
    print(json.dumps(checks, sort_keys=True, indent=2))
    print(f"Checked {verify_report(report, checks)} panels of the stored aggregate report.")

