"""Small-instance adversarial review using transportation LP and independent budget enumeration."""
from collections import Counter
from itertools import product
import argparse
import json
from pathlib import Path
import sys
import numpy as np
from oracle import Transport, require

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "robust"))
from endpoints import Endpoints  # only implementation under review


def margin_data(n, width, breaks, rng):
    rows = np.zeros((n, width), np.int64)
    start = np.zeros(n, np.int64)
    end = np.zeros(n, np.int64)
    for l in range(n):
        for r in range(l, min(l + width, n)):
            if breaks[l:r].any():
                continue
            mass = int(rng.integers(0, 8))
            rows[r, r - l] = mass
            start[l] += mass
            end[r] += mass
    return rows, start, end


def check_pair(a, law, x, y):
    lower, upper = a.pair(x, y)
    require(law.bounds(x, y) == (lower, upper), "LP pair bounds")
    zmax = a.from_table(law.witness(x, y))
    zmin = a.from_table(law.witness(y, x))
    coeff = a.coverage(x) - a.coverage(y)
    require(int(zmax @ coeff) == upper and int(zmin @ coeff) == lower, "LP pair witnesses")


def small():
    stats = Counter()
    rng = np.random.default_rng(20261216)
    for n in range(1, 8):
        masks = np.asarray(list(product([False, True], repeat=n)))
        for t in range(4):
            breaks = rng.random(n) < (.25 if t else 0.)
            breaks[-1] = True
            w, s, e = margin_data(n, 3, breaks, rng)
            a = Transport(s, e, breaks)
            a.from_table(w)
            law = Endpoints(s, e, breaks)
            require(np.array_equal(a.fifo(), a.from_table(law.base)), "FIFO base")
            item = [sum(w[r, r-l] for l, r in a.edges if l <= i <= r) for i in range(n)]
            require(item == law.item.tolist(), "item marginals")
            stats["valid_domains"] += 1
            for _ in range(12):
                x, y = masks[rng.integers(len(masks), size=2)]
                check_pair(a, law, x, y)
                stats["pairwise_lp_bounds"] += 1
                stats["extreme_witnesses"] += 2
            cost = rng.integers(0, 5, n)
            k = (min(3, n), 0, min(2, n), min(n, 4))[t]
            cap = (None, 0, 0, int(cost.sum() // 2))[t]
            feasible = [z for z in masks if a.feasible(z, cost, k, cap)]
            lower = [a.lp(a.coverage(y), maximize=False)[0] for y in feasible]
            stats["absolute_coverage_lp"] += len(feasible)
            keep, score = law.maximin(cost, k, cap)
            require(score == max(lower) == a.lp(a.coverage(keep), False)[0], "maximin mismatch")
            require(a.feasible(keep, cost, k, cap), "maximin feasibility")
            # For modest sets enumerate every pair. Otherwise take a fixed seeded block of X.
            chosen = feasible if len(feasible) <= 20 else [feasible[j] for j in
                      rng.choice(len(feasible), 7, replace=False)]
            risks = []
            for x in chosen:
                cx = a.coverage(x)
                exact = max(a.lp(a.coverage(y) - cx)[0] for y in feasible)
                stats["rival_lp"] += len(feasible)
                cert = law.regret(x, cost, k, cap)
                require(cert.regret == exact, "LP exact regret")
                witness = a.from_table(cert.witness)
                require(a.feasible(cert.rival, cost, k, cap), "infeasible rival")
                require(int(witness @ (a.coverage(cert.rival) - cx)) == exact, "regret witness")
                require(int(a.coverage(cert.rival) @ witness) == max(int(a.coverage(y) @ witness)
                        for y in feasible), "witness is not best-response")
                risks.append(exact)
                stats["exact_regret_cases"] += 1
            if len(chosen) == len(feasible) and n > 1 and t in (0, 3):
                value, x, steps = a.minimax(cost, k, cap, keep)
                require(value == min(risks) and law.regret(x, cost, k, cap).regret == value,
                        "minimax vs full enumeration")
                stats["cut_minimax_checks"] += 1
                stats["cut_rounds"] += steps
    return stats


def feasibility():
    rng = np.random.default_rng(3284)
    stats = Counter()
    for n in range(1, 10):
        for _ in range(30):
            cut = rng.random(n) < .18
            m = int(rng.integers(0, 8))
            left = np.bincount(rng.integers(n, size=m), minlength=n)
            right = np.bincount(rng.integers(n, size=m), minlength=n)
            a = Transport(left, right, cut)
            feasible = a.lp(np.zeros(a.m), allow_infeasible=True) is not None
            try:
                law = Endpoints(left, right, cut)
            except ValueError:
                require(not feasible, "false rejection")
                stats["infeasible"] += 1
            else:
                require(feasible, "infeasible distribution accepted")
                a.from_table(law.base)
                stats["feasible"] += 1
                stats["zero_mass"] += int(a.total == 0)
    return stats


def wider():
    rng = np.random.default_rng(17345)
    stats = Counter()
    for n in range(1, 10):
        for width in range(1, n + 1):
            for trial in range(2):
                cuts = rng.random(n) < (.22 if trial else 0)
                w, s, e = margin_data(n, width, cuts, rng)
                a = Transport(s, e, cuts, width)
                a.from_table(w)
                fifo = a.fifo()
                stats["domains"] += 1
                for _ in range(10):
                    x = rng.random(n) < .65
                    coeff = a.coverage(x)
                    require(a.lp(coeff, False)[0] == int(fifo @ coeff), "wider FIFO lower")
                    stats["absolute_lp_checks"] += 1
    # Width four: a two-element block with no isolated position can be uncertain.
    ab = Transport([1, 1, 0, 0], [0, 0, 1, 1], width=4)
    x = np.asarray([0, 1, 1, 0], bool)
    low, high = ab.pair(x, np.zeros(4, bool))
    require((low, high) == (0, 1), "width four")
    stats["width_four_lower"] = low
    stats["width_four_upper"] = high
    # Neighboring singleton maxima are not independently attainable.
    ac = Transport([1, 1, 1, 0], [0, 1, 1, 1])
    x = np.array([0, 1, 0, 0], bool)
    y = np.array([0, 0, 1, 0], bool)
    u, v = ac.coverage(x), ac.coverage(y)
    require(ac.lp(u)[0] == ac.lp(v)[0] == ac.lp(u + v)[0] == 1, "coupled singleton")
    # Marginal one-sided bounds cannot be subtracted independently.
    z = np.array([0, 1, 0, 1], bool)
    require(ac.pair(x, z) == (0, 0) and ac.lp(ac.coverage(z), False)[0] == 0,
            "same-coupling difference")
    return stats


def distinguishing_examples():
    out = []
    for s, e, k, expected in (([4, 3, 0], [1, 3, 3], 1, (2, 1)),
                               ([6, 9, 0, 4], [0, 5, 7, 7], 2, (3, 2))):
        n = len(s)
        a = Transport(s, e)
        masks = [np.asarray(x, bool) for x in product((0, 1), repeat=n) if sum(x) <= k]
        coverage = [a.coverage(x) for x in masks]
        floors = [a.lp(c, False)[0] for c in coverage]
        regret = [max(a.lp(y - x)[0] for y in coverage) for x in coverage]
        require(floors.count(max(floors)) == regret.count(min(regret)) == 1, "unique examples")
        x = masks[floors.index(max(floors))]
        y = masks[regret.index(min(regret))]
        costs = np.ones(n, np.int64)
        value, alternative, steps = a.minimax(costs, k, None, x)
        require(np.array_equal(y, alternative), "cut minimax selection")
        require((regret[floors.index(max(floors))], value) == expected, "known regrets")
        out.append(dict(start=s, end=e, k=k, maximin=np.flatnonzero(x).tolist(),
                        minimax=np.flatnonzero(y).tolist(), maximin_regret=expected[0],
                        optimal_regret=value, cuts=steps))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    record = dict(small=small(), feasibility=feasibility(), wider=wider(),
                  examples=distinguishing_examples())
    raw = (json.dumps(record, sort_keys=True, indent=2) + "\n").encode()
    path = ROOT / "lp_checks.json"
    if args.write:
        path.write_bytes(raw)
    else:
        require(path.read_bytes().replace(b"\r\n", b"\n") == raw, "aggregate check")
    print("PASS", record)


if __name__ == "__main__":
    main()
