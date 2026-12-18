"""Independent all-turn regret scan. Award an isolation bonus only when a run ends.

The three-state decision routine here never builds a signed objective. Endpoint
geometry is shared with the theorem, and the separate LP/MIP audit checks it.
"""
from pathlib import Path
import argparse
import json
import numpy as np
from numba import njit
from actual import inputs, joint, choose, score
from oracle import require

ROOT = Path(__file__).resolve().parent


@njit
def opt(fifo, bonus, words, cap):
    n = len(words)
    k = min(n, 10)
    old = np.full((3, k + 1, cap + 1), -1, np.int64)
    nxt = np.empty_like(old)
    old[0, 0, 0] = 0
    for i in range(n):
        cost = words[i]
        nxt.fill(-1)
        # Last action not selected, selected alone, or selected with its left neighbor.
        for q in range(min(k, i) + 1):
            for v in range(cap + 1):
                x = old[0, q, v]
                y = old[1, q, v]
                z = old[2, q, v]
                # Closing the preceding singleton adds the bonus; extending it does not.
                closing = y + bonus[i - 1] if i and y >= 0 else y
                nxt[0, q, v] = max(x, closing, z)
                if v + cost > cap or q == k:
                    continue
                if x >= 0:
                    nxt[1, q + 1, v + cost] = x + fifo[i, 0]
                if y >= 0 or z >= 0:
                    bridge = max(y, z + fifo[i, 2] if z >= 0 else -1)
                    nxt[2, q + 1, v + cost] = bridge + fifo[i, 0] + fifo[i, 1]
        old, nxt = nxt, old
    # The final position cannot be an interior singleton with positive uncertainty.
    return old.max()


def stats(values):
    x = np.asarray(values)
    return dict(mean=round(float(x.mean()), 9),
                quantiles_50_90_95_99_100=np.percentile(x, [50, 90, 95, 99, 100]).round(9).tolist(),
                zero=int((x == 0).sum()), le_1pct=int((x <= .01).sum()))


def regrets(fifo, selection, words, cap):
    delta = np.zeros(len(words), np.int64)
    delta[1:-1] = np.minimum(fifo[1:-1, 1], fifo[2:, 1])
    if cap is None:
        words = np.zeros_like(words)
        cap = 0
    observed = {}
    for key, x in selection.items():
        blocked = np.r_[False, (~x[:-2]) & x[1:-1] & (~x[2:]), False]
        bonus = delta * (~blocked)
        value = opt(fifo, bonus, words, int(cap)) - score(fifo, x)
        require(0 <= value <= fifo.sum(), "regret range")
        observed[key] = int(value)
    return observed


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    values = {name: {t: [] for t in "LDMI"} for name in ("cap_F_words", "ten")}
    rows, ambiguous_centers, ambiguous_turns = 0, 0, 0
    for j, (_, _, w, words, cut, item, cap, _, _) in enumerate(inputs()):
        _, _, per_item, fifo = joint(w, cut)
        rows += len(w)
        uncertain = int(np.count_nonzero(np.minimum(fifo[1:-1, 1], fifo[2:, 1])))
        ambiguous_centers += uncertain
        ambiguous_turns += int(uncertain > 0)
        for label, limit in (("cap_F_words", cap), ("ten", None)):
            x = choose(w, fifo, per_item, item, words, limit)
            scores = regrets(fifo, x, words, limit)
            for key, risk in scores.items():
                values[label][key].append(risk / int(w.sum()))
        if (j + 1) % 1000 == 0:
            print("Scanned", j + 1, "turns", flush=True)
    reference = json.loads((ROOT.parent / "robust" / "results.json").read_bytes())
    report = {"counts": dict(rows=rows, ambiguous_rows=ambiguous_centers, ambiguous_turns=ambiguous_turns)}
    for key, value in report["counts"].items():
        require(reference["counts"][key] == value, "shape summary")
    for label, rules in values.items():
        report[label] = {}
        for key, results in rules.items():
            data = stats(results)
            require(len(results) == 3766, "denominator")
            require(data == reference[label]["rules"][key]["regret"], ("published risk", key, data))
            report[label][key] = data
    report["computed_regrets"] = sum(len(v) for s in values.values() for v in s.values())
    out = ROOT / "full_regret.json"
    raw = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    if args.write:
        out.write_bytes(raw)
    else:
        require(raw == out.read_bytes().replace(b"\r\n", b"\n"), "saved scan")
    print("PASS independently recomputed", report["computed_regrets"], "worst regrets")


if __name__ == "__main__":
    main()
