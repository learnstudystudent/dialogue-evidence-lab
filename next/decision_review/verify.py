"""Independent score-to-result replay. No project imports. Read-only source artifacts."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from itertools import product

import numpy as np
from numba import njit

ROOT = Path(__file__).resolve().parent
DEC = ROOT.parent / "decision"
CACHE = DEC / ".cache"
SEED = 20261216


def check(ok, label):
    if not ok:
        raise AssertionError(label)


@njit
def four_state(weights, costs, width, cap):
    """State (last bit, preceding bit), even when the last bit is zero.

    Scores are propagated forward using all allowed actions. No gold memberships.
    Ties prefer lower count, cost, then lexicographically smaller reversed masks.
    """
    n = len(costs)
    to = np.empty((n, 4, width + 1, cap + 1), np.int8)
    old = np.full((4, width + 1, cap + 1), -1, np.int64)
    new = np.empty_like(old)
    old[0, 0, 0] = 0
    for i in range(n):
        new[:] = -1
        for prev in range(4):
            last = prev >> 1
            add = weights[i, 0] + last * weights[i, 1] + (prev == 3) * weights[i, 2]
            for j in range(min(i, width) + 1):
                for fee in range(cap + 1):
                    x = old[prev, j, fee]
                    if x < 0:
                        continue
                    if x > new[last, j, fee]:
                        new[last, j, fee] = x
                        to[i, last, j, fee] = prev
                    cost = fee + costs[i]
                    if cost <= cap and j < width and x + add > new[2 + last, j + 1, cost]:
                        new[2 + last, j + 1, cost] = x + add
                        to[i, 2 + last, j + 1, cost] = prev
        old, new = new, old
    best = old.max()
    seen = False
    result = np.zeros(n, np.bool_)
    for j in range(width + 1):
        if seen:
            break
        for fee in range(cap + 1):
            if seen:
                break
            for state in range(4):
                if old[state, j, fee] == best:
                    mode = state
                    count = j
                    bill = fee
                    seen = True
                    break
    for i in range(n - 1, -1, -1):
        prior = to[i, mode, count, bill]
        if mode >= 2:
            result[i] = True
            count -= 1
            bill -= costs[i]
        mode = prior
    if count or bill or mode:
        raise ArithmeticError("invalid reconstruction")
    return result, best


@njit
def independent_items(values, costs, width, cap):
    # Full history, so every transition reads only the previous layer.
    n = len(values)
    history = np.full((n + 1, width + 1, cap + 1), -1, np.int64)
    history[0, 0, 0] = 0
    for i in range(n):
        for q in range(min(width, i + 1) + 1):
            for z in range(cap + 1):
                incumbent = history[i, q, z]
                if q and z >= costs[i]:
                    old = history[i, q - 1, z - costs[i]]
                    if old >= 0:
                        incumbent = max(incumbent, old + values[i])
                history[i + 1, q, z] = incumbent
    idx = history[n].argmax()
    q = idx // (cap + 1)
    z = idx % (cap + 1)
    best = history[n, q, z]
    result = np.zeros(n, np.bool_)
    for i in range(n - 1, -1, -1):
        if history[i + 1, q, z] != history[i, q, z]:
            result[i] = True
            q -= 1
            z -= costs[i]
    if q or z:
        raise ArithmeticError("invalid item reconstruction")
    return result, best


@njit
def greedy(weights, costs, k, cap):
    choice = np.zeros(len(costs), np.bool_)
    while k > 0:
        best_gain, best_count = 0, 1
        a = b = 0
        for i in range(len(costs)):
            for size in range(1, min(i + 1, 3) + 1):
                if weights[i, size - 1] <= 0:
                    continue
                start = i - size + 1
                fee = count = 0
                for idx in range(start, i + 1):
                    if not choice[idx]:
                        fee += costs[idx]
                        count += 1
                if not (0 < count <= k and fee <= cap):
                    continue
                if weights[i, size - 1] * best_count > best_gain * count:
                    best_gain, best_count = weights[i, size - 1], count
                    a, b = start, i + 1
        if not best_gain:
            break
        for idx in range(a, b):
            if not choice[idx]:
                choice[idx] = True
                k -= 1
                cap -= costs[idx]
    return choice


def decode(g, single, run, words, budget, k=10):
    w = np.zeros((len(words), 3), np.int64)
    ends = np.repeat(np.arange(len(words)), run)
    starts = ends - (np.arange(len(g)) - np.repeat(np.cumsum(run) - run, run))
    check(starts.min() >= 0 and (ends - starts).max() <= 2, "group spans")
    lengths = ends - starts
    w[ends, lengths] = g
    # Sweep interval endpoints. Each group adds its score to every element.
    delta = np.zeros(len(words) + 1, np.int64)
    np.add.at(delta, starts, g)
    np.add.at(delta, ends + 1, -g)
    marg = np.cumsum(delta)[:-1]
    c = words.astype(np.int64, copy=True)
    if budget is None or budget >= int(sum(sorted(c, reverse=True)[:k])):
        c[:] = 0
        budget = 0
    d, best = four_state(w, c, k, budget)
    im, vi = independent_items(single, c, k, budget)
    mm, vm = independent_items(marg, c, k, budget)
    gr = greedy(w, c, k, budget)
    check(single[im].sum() == vi and marg[mm].sum() == vm, "item optimum reconstruction")
    masks = np.array((d, im, mm, gr))
    check(np.all(masks.sum(axis=1) <= k) and np.all(masks @ c <= budget), "feasibility")
    covered = np.column_stack((np.zeros(4, np.int64), masks.cumsum(axis=1)))
    hits = (covered[:, ends + 1] - covered[:, starts]) == (lengths + 1)
    scores = hits @ g
    check(best == scores[0] == max(scores), "joint objective reconstruction")
    return masks, scores, (int(vi), int(vm))


def brute_tests():
    rng = np.random.default_rng(34289)
    total = 0
    for n in range(1, 11):
        for _ in range(8):
            k, b = int(rng.integers(1, n + 1)), int(rng.integers(0, 12))
            words = rng.integers(0, 6, n)
            run = np.minimum(np.arange(1, n + 1), rng.integers(1, 4, n))
            spans = [set(range(j - d, j + 1)) for j in range(n) for d in range(run[j])]
            g = rng.integers(0, 5, len(spans))
            v = rng.integers(0, 7, n)
            masks, scores, opts = decode(g, v, run, words, b, k)
            def objectives(mask):
                x = set(np.flatnonzero(mask))
                return (sum(score for score, s in zip(g, spans) if s <= x),
                        sum(v[j] for j in x), sum(score * len(x & s) for score, s in zip(g, spans)))
            eligible = [m for m in product((False, True), repeat=n)
                        if sum(m) <= k and sum(w * x for w, x in zip(words, m)) <= b]
            expected = np.max(np.asarray(list(map(objectives, eligible))), axis=0)
            check(tuple(expected) == (scores[0], *opts), "brute force")
            for j, m in enumerate(masks[:3]):
                check(objectives(m)[j] == expected[j], "brute mask")
            total += len(eligible)
    return total


def interval(diff, cluster):
    # One resampling matrix for all paired differences. Use counts per cluster.
    keys = sorted(set(cluster))
    sums = np.array([diff[cluster == key].sum(axis=0) for key in keys], np.int64)
    sizes = np.array([(cluster == key).sum() for key in keys], np.int64)
    rng = np.random.Generator(np.random.PCG64(SEED))
    result = []
    size = len(keys)
    for _ in range(100):
        draw = rng.integers(0, size, (100, size))
        freq = np.zeros((100, size), dtype=np.int64)
        np.add.at(freq, (np.arange(100)[:, None], draw), 1)
        result.append(100 * (freq @ sums) / (freq @ sizes)[:, None])
    samples = np.sort(np.concatenate(result), axis=0)
    return [[round(float(v), 6) for v in pair] for pair in
            zip(samples[249] * .025 + samples[250] * .975,
                samples[9749] * .975 + samples[9750] * .025)]


def load_scores(fold, mode, target):
    label = str(fold) if mode == "held_out" else "all"
    details = target["training"]["folds"][label]
    check(details["training"] == [i for i in range(4) if str(i) != label], "training folds")
    scores = []
    for task in "gi":
        x = np.load(CACHE / f"score_{label}_{fold}_{task}.npy", allow_pickle=False)
        check(x.dtype == np.int64 and 0 <= x.min() <= x.max() <= 10**9, "score bounds")
        check(sha256(x.astype("<i8").tobytes()).hexdigest() == details["scores"][str(fold) + task],
              "score hash")
        scores.append(x)
    return scores


def fold_eval(fold, mode, target, capped):
    label = str(fold) if mode == "held_out" else "all"
    with np.load(CACHE / f"validation_{fold}.npz", allow_pickle=False) as z:
        meta, grid, base, fees = (z[a].astype(np.int64) for a in ("meta", "grid", "base", "costs"))
    g, item = load_scores(fold, mode, target)
    a = b = 0
    results, spent, counts, objective = [], [], [], []
    for row in meta:
        n = int(row[7])
        run = grid[a:a + n, 0]
        words = grid[a:a + n, 1]
        ng = int(sum(run))
        cap = int(row[6]) if capped else None
        masks, scores, _ = decode(g[b:b + ng], item[a:a + n], run, words, cap)
        # Only evaluate after all four selections are fixed.
        membership = grid[a:a + n, 2]
        check((membership.sum() == row[3]) == bool(row[4]), "pool eligibility")
        results.append((masks @ membership == row[3]).astype(np.int64))
        spent.append(masks @ words)
        counts.append(masks.sum(axis=1))
        objective.append(scores)
        a += n
        b += ng
    check(a == len(item) == len(grid) and b == len(g), "score alignment")
    y, costs, count, scores = map(np.asarray, (results, spent, counts, objective))
    if capped:
        check(np.all(costs <= meta[:, 6:7]), "real word cap")
    # Check the previously emitted per-turn artifact only after independent re-decoding.
    with np.load(CACHE / f"decoded_{label}_{fold}.npz", allow_pickle=False) as old:
        offset = 4 * int(capped)
        for key, actual in (("y", y), ("spend", costs), ("count", count)):
            check(np.array_equal(actual, old[key][:, offset:offset + 4]), (fold, mode, capped, key))
    idx = 8 * int(capped) + 2
    check(np.array_equal(fees[:, idx], meta[:, 6]), "F cap")
    print("PASS", mode, label, fold, "cap" if capped else "ten", y.sum(axis=0), flush=True)
    return meta, np.column_stack((base[:, idx], y)), costs, count, scores


def compute(mode, target, capped):
    batches = [fold_eval(f, mode, target, capped) for f in range(4)]
    meta, y, costs, count, score = [np.concatenate(rows) for rows in zip(*batches)]
    record = target[mode]["cap_F_words" if capped else "ten"]
    check(len(y) == record["n"] == 3766, "validation denominator")
    check(len(set(meta[:, 0])) == record["dialogues"] == 661, "dialogues")
    check(len(set(meta[:, 1])) == record["document_sets"] == 273 and np.all(meta[:, 9] == 1),
          "single-document reference sets")
    methods = "FDIMG"
    for j, name in enumerate(methods):
        check(record["hits"][name] == y[:, j].sum(), "published hits")
        if j:
            check(record["word_sum"][name] == costs[:, j - 1].sum(), "total words")
            check(record["unit_sum"][name] == count[:, j - 1].sum(), "total spans")
    diffs = y[:, 1:2] - y[:, [0, 2, 3, 4]]
    dlg = interval(diffs, meta[:, 0])
    doc = interval(diffs, meta[:, 1])
    out = dict(dialogues=661, rounds=len(y), documents=273,
               hits=dict(zip(methods, map(int, y.sum(axis=0)))),
               words=dict(zip("DIMG", map(int, costs.sum(axis=0)))),
               items=dict(zip("DIMG", map(int, count.sum(axis=0)))),
               strictly_better_group_objective=dict(zip("IMG", map(int, (score[:, 0:1] > score[:, 1:]).sum(axis=0)))),
               comparisons={})
    for j, opponent in enumerate("FIMG"):
        d = diffs[:, j]
        row = dict(win=int((d > 0).sum()), loss=int((d < 0).sum()), net=int(d.sum()),
                   pp=round(100 * int(d.sum()) / len(d), 6), ci_dialogue=dlg[j], ci_docset=doc[j])
        check(row == record["D_against"][opponent], ("CI or comparison", opponent, row))
        row["domain_net"] = {domain: int((part[1][:, 1] - part[1][:, methods.index(opponent)]).sum())
                             for domain, part in zip(target["domains"], batches)}
        row["single_vs_multiple_net"] = [int(d[meta[:, 3] == 1].sum()), int(d[meta[:, 3] > 1].sum())]
        row["same_vs_switched_net"] = [int(d[meta[:, 2] == v].sum()) for v in (1, 0)]
        row["inside_shape_vs_outside_net"] = [int(d[meta[:, 8] == v].sum()) for v in (1, 0)]
        out["comparisons"][opponent] = row
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    target = json.loads((DEC / "results.json").read_bytes())
    check(sha256((DEC / "PROTOCOL.md").read_bytes()).hexdigest() ==
          "2cfdcb21e9903266edfbfece97f26c23561d5915fd444b52634ea1b7ce0fa15a", "protocol")
    record = {"brute_force_subsets": brute_tests()}
    for mode in ("held_out", "pooled"):
        record[mode] = {}
        for cap in (True, False):
            item = compute(mode, target, cap)
            record[mode]["cap_F_words" if cap else "ten"] = item
            print("PASS", mode, cap, item["hits"], flush=True)
    raw = (json.dumps(record, sort_keys=True, indent=2) + "\n").encode()
    path = ROOT / "verify.json"
    if args.write:
        path.write_bytes(raw)
    else:
        check(path.read_bytes().replace(b"\r\n", b"\n") == raw, "saved verification")
    print("PASS independent score decoding and paired confidence intervals")


if __name__ == "__main__":
    main()
