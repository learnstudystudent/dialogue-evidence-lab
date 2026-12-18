"""Exhaustive small integer transportation tables and feasible masks. No main-project imports."""
from collections import Counter, defaultdict
from itertools import product, combinations_with_replacement
import argparse
import json
from pathlib import Path
import numpy as np
from disjoint import minimize, minimize_detailed, pack

ROOT = Path(__file__).resolve().parent


def check(ok, msg):
    if not ok:
        raise AssertionError(msg)


def examples(n, max_mass):
    cells = [(i, j) for i in range(n) for j in range(i, min(n, i+3))]
    result = defaultdict(list)
    for mass in range(max_mass + 1):
        for rows in combinations_with_replacement(cells, mass):
            ll = tuple(sum(i == a for i, j in rows) for a in range(n))
            rr = tuple(sum(j == a for i, j in rows) for a in range(n))
            result[ll, rr].append(rows)
    return result


def canonical(n, ll, rr, tables):
    # Sort endpoint copies independently. This is a literal, unweighted matching.
    left = [i for i, mult in enumerate(ll) for _ in range(mult)]
    right = [i for i, mult in enumerate(rr) for _ in range(mult)]
    rows = tuple(zip(left, right))
    check(rows in tables, "sorted matching is legal")
    fifo = np.zeros((n, 3), np.int64)
    for i, j in rows:
        fifo[j, j-i] += 1
    # Recover variation from the largest observed change of each singleton.
    delta = [max(t.count((i, i)) for t in tables) - rows.count((i, i)) for i in range(n)]
    return fifo, np.array(delta, np.int64)


def test(n, mass, rng):
    families = examples(n, mass)
    masks = np.array(list(product((False, True), repeat=n)))
    covers = {(i, j): masks[:, i:j+1].all(axis=1).astype(np.int64)
              for i in range(n) for j in range(i, min(n, i+3))}
    counts = Counter(n=n, pairs_of_margins=len(families))
    iso = masks & ~np.column_stack((np.zeros(len(masks), bool), masks[:, :-1])) & (
        ~np.column_stack((masks[:, 1:], np.zeros(len(masks), bool))))
    for (left, right), tables in families.items():
        counts["tables"] += len(tables)
        counts["ambiguous"] += int(len(tables) > 1)
        fifo, delta = canonical(n, left, right, tables)
        truth = np.array([sum((covers[cell] for cell in t), start=np.zeros(len(masks), np.int64))
                          for t in tables])
        base_scores = np.min(truth, axis=0)
        immutable = fifo.copy()
        for cost, k, budget in [
                (np.ones(n, np.int64), 1, None),
                (rng.integers(0, 4, n), int(rng.integers(0, n + 2)), int(rng.integers(0, 7))),
                (np.arange(n) % 3 * 2, 2, 3),
                (np.zeros(n, np.int64), n, 0)]:
            eligible = masks.sum(axis=1) <= k
            if budget is not None:
                eligible &= masks @ cost <= budget
            # Direct finite minimax, with each admissible coupling shared between the two sides.
            table = truth[:, eligible]
            risks = (table.max(axis=1)[:, None] - table).max(axis=0)
            best = int(risks.min())
            res = minimize_detailed(fifo, delta, cost, k, budget)
            choice = np.all(masks[eligible] == res.selected, axis=1)
            check(choice.sum() == 1 and best == res.optimum == int(risks[choice][0]), "minimax")
            check(np.array_equal(fifo, immutable), "base mutated")
            counts["minimax_comparisons"] += 1
            counts["admissible_choice_couplings"] += int(table.size)
            counts["nonzero_regrets"] += int(best > 0)
            counts["visited_nodes"] += res.nodes
            counts["fixed_rival_pruned"] += res.fixed_rival_pruned
        # Independently test a random subproblem including forbidden isolates.
        need = rng.random(n) < .18
        ban = rng.random(n) < .27
        fee = rng.integers(0, 4, n)
        limit = int(rng.integers(0, 6))
        reward = rng.integers(0, 6, n)
        k = int(rng.integers(0, n + 1))
        valid = ((masks.sum(axis=1) <= k) & (masks @ fee <= limit) &
                 np.all(iso[:, need], axis=1) & ~np.any(iso[:, ban], axis=1))
        values = base_scores + iso @ reward
        value, mask = pack(fifo, reward, fee, limit, need, ban, k)
        if valid.any():
            check(value == int(values[valid].max()) and
                  np.any(np.all(masks[valid & (values == value)] == mask, axis=1)), "constrained DP")
        else:
            check(value == -1, "invalid constraints admitted")
        counts["constrained_pack_checks"] += 1
    return counts


def harder():
    """Enumerate all supported transports for seeded, higher-mass endpoint pairs."""
    rng = np.random.default_rng(4723307)
    totals = Counter()
    for n in (4, 5, 6, 7, 8):
        masks = np.array(list(product((False, True), repeat=n)))
        edges = [(i, j) for i in range(n) for j in range(i, min(i+3, n))]
        indicators = np.column_stack([masks[:, i:j+1].all(axis=1) for i, j in edges]).astype(np.int64)
        for _ in range(60):
            fifo = np.zeros((n, 3), np.int64)
            fifo[:, 0] = rng.integers(0, 4, n)
            fifo[1:, 1] = rng.integers(1, 6, n-1)
            delta = np.r_[0, np.minimum(fifo[1:-1, 1], fifo[2:, 1]), 0]
            start = fifo[:, 0] + np.r_[fifo[1:, 1], 0]
            remaining = fifo.sum(axis=1).copy()
            tables = []
            def enumerate_rows(i, prefix):
                if i == n:
                    if not remaining.any():
                        tables.append(prefix)
                    return
                stop = min(i + 3, n)
                # End i cannot be served by any later start, so its allocation is forced.
                row_zero = int(remaining[i])
                residual = int(start[i]) - row_zero
                if residual < 0 or (stop == i+1 and residual):
                    return
                if stop == i + 3:
                    opts = ((row_zero, z, residual-z) for z in range(residual+1))
                elif stop == i + 2:
                    opts = [(row_zero, residual)]
                else:
                    opts = [(row_zero,)]
                for alloc in opts:
                    if any(v > remaining[i+k] for k, v in enumerate(alloc)):
                        continue
                    remaining[i:stop] -= alloc
                    enumerate_rows(i+1, prefix + alloc)
                    remaining[i:stop] += alloc
            enumerate_rows(0, ())
            require_tables = np.array(tables, dtype=np.int64)
            check(len(tables) > 0 and np.array_equal(remaining, fifo.sum(axis=1)), "transport enumeration")
            scores = indicators @ require_tables.T
            totals["endpoint_pairs"] += 1
            totals["enumerated_tables"] += len(tables)
            for k in (1, 2, 3):
                c = rng.integers(0, 5, n)
                cap = int(rng.integers(2, 9))
                keep = (masks.sum(axis=1) <= k) & ((masks @ c) <= cap)
                allowed = scores[keep]
                losses = (allowed.max(axis=0) - allowed).max(axis=1)
                result = minimize_detailed(fifo, delta, c, k, cap)
                found = np.all(masks[keep] == result.selected, axis=1)
                check(found.sum() == 1 and int(losses[found][0]) == result.optimum == int(losses.min()),
                      "larger direct minimax")
                totals["budget_cases"] += 1
                totals["admissible_choice_couplings"] += int(allowed.size)
                totals["positive_regret"] += int(result.optimum > 0)
                totals["multiple_nodes"] += int(result.nodes > 1)
                totals["max_nodes"] = max(totals["max_nodes"], result.nodes)
    return totals


def invalid():
    w = np.array([[1, 0, 0], [0, 3, 0], [0, 3, 0]])
    d = np.array([0, 3, 0])
    c = np.ones(3, np.int64)
    opt, action, nodes = minimize(w, d, c, k=1)
    check(opt == 1 and action.tolist() == [False, True, False] and nodes >= 0, "public API")
    bad = [(w, [0, 1, 0], c, 2, None), (w, d, [1, -1, 2], 2, None),
           (w, d, c, -1, None), (w, d, c, 1, -1), (w, d, c, True, None),
           (w[1:], d[1:], c[1:], 1, None), (w.astype(float), d, c, 1, None),
           ([[1, 0, 0], [1, 0, 0], [0, 0, 1]], [0, 0, 0], c, 1, None)]
    for args in bad:
        try:
            minimize(*args)
        except ValueError:
            continue
        raise AssertionError("bad input accepted")
    return len(bad)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rng = np.random.Generator(np.random.PCG64(20261216))
    reports = [test(n, 5 if n < 5 else 4, rng) for n in range(1, 7)]
    data = dict(exhaustive=reports, rejected=invalid(), higher_mass=harder())
    raw = (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()
    path = ROOT / "disjoint_tests.json"
    if args.write:
        path.write_bytes(raw)
    else:
        check(path.read_bytes().replace(b"\r\n", b"\n") == raw, "saved checks")
    print("PASS", {key: sum(r[key] for r in reports) for key in reports[-1] if key != "n"},
          data["higher_mass"])


if __name__ == "__main__":
    main()
