"""Sharp examples for the midpoint approximation. All 25 candidate pairs by LP."""
from pathlib import Path
import argparse
import json
import sys
import numpy as np
from oracle import Transport, require

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "minimax"))
from minimax import minimize
from endpoints import Endpoints


def test(m, d):
    # All lengths are at most three. Only empty or singleton actions are feasible.
    a, b = 2 * m + d, 2 * m
    start = [a, a, b, m]
    end = [0, a, a, 3 * m]
    oracle = Transport(start, end)
    actions = np.vstack((np.zeros((1, 4), bool), np.eye(4, dtype=bool)))
    coeff = [oracle.coverage(x) for x in actions]
    lower = [oracle.lp(z, maximize=False)[0] for z in coeff]
    upper = [oracle.lp(z)[0] for z in coeff]
    require(lower == [0, 0, 0, 0, m], "lower")
    require(upper == [0, 0, a, b, m], "upper")
    risk = [max(oracle.lp(y - x)[0] for y in coeff) for x in coeff]
    require(risk == [a, a, b, a, a - m], "regret")
    midpoint = [i + j for i, j in zip(lower, upper)]
    chosen = int(np.argmax(midpoint))
    optimal = int(np.argmin(risk))
    require(chosen == 2 and optimal == 4 and risk.count(risk[optimal]) == 1, "endpoint choices")
    require(midpoint.count(max(midpoint)) == (1 if d else 3), "midpoint tie")
    law = Endpoints(start, end)
    actual = minimize(law, np.ones(4, np.int64), k=1)
    require((actual.closed and np.array_equal(actual.midpoint, actions[chosen]) and
             np.array_equal(actual.selected, actions[optimal]) and
             actual.initial == b and actual.optimum == m + d), "target implementation")
    return dict(m=m, increment=d, midpoint_regret=b, optimal_regret=m+d, midpoint_unique=bool(d),
                ratio=round(b / (m+d), 10))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = [test(m, d) for d in (0, 1) for m in (2, 3, 10, 100, 1000, 10**6)]
    out = ROOT / "tight.json"
    raw = (json.dumps(result, sort_keys=True, indent=2) + "\n").encode()
    if args.write:
        out.write_bytes(raw)
    else:
        require(out.read_bytes().replace(b"\r\n", b"\n") == raw, "tight examples")
    print("PASS", len(result), "LP-checked midpoint examples", result[-1])


if __name__ == "__main__":
    main()
