"""Disjoint branch verification of the four largest public-score minimax searches.

This check shares the isolation characterization. It does not call main search
code or its packing routine. Required bits are hard constraints, previously
tried isolates are forbidden, and no negative group coefficients are needed.
"""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import numpy as np
from disjoint import minimize_detailed
from actual import inputs, joint
from oracle import Transport, require

ROOT = Path(__file__).resolve().parent


def solve(oracle, fifo, costs, cap, k=10, independent_mip=True):
    n = len(fifo)
    delta = np.zeros(n, np.int64)
    if n > 2:
        delta[1:-1] = np.minimum(fifo[1:-1, 1], fifo[2:, 1])
    best, picked, nodes, pruned = minimize_detailed(fifo, delta, costs, k, cap)
    require(oracle.feasible(picked, costs, k, cap), "optimal witness infeasible")
    if independent_mip:
        require(oracle.adversary(picked, costs, k, cap)[0] == best, "independent unrestricted adversary")
    return best, nodes, pruned


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    cache = ROOT.parent / "minimax" / ".cache" / "held_out.npz"
    with np.load(cache, allow_pickle=False) as z:
        effort = z["nodes"][:, 0]
    selected = set(map(int, np.argsort(-effort, kind="stable")[:4]))
    values, positions, explored = [], [], []
    for j, row in enumerate(inputs()):
        if j not in selected:
            continue
        _, _, w, costs, cut, _, cap, _, _ = row
        start, end, _, fifo = joint(w, cut)
        a = Transport(start, end, cut)
        value, nodes, pruned = solve(a, fifo, costs, cap)
        print("Checked", int(effort[j]), "main nodes", nodes, "disjoint nodes", pruned,
              "fixed-rival cuts", flush=True)
        explored.append((nodes, pruned))
        positions.append(j)
        values.append((a.total, value))
    computed = np.asarray(values, dtype="<i8")
    digest = sha256(computed.tobytes()).hexdigest()
    print("Independent disjoint search digest", digest, flush=True)
    with np.load(cache, allow_pickle=False) as z:
        ref = np.column_stack((z["totals"][positions], z["scores"][positions, 0, 3]))
        require(np.array_equal(ref, computed), "hard partition mismatch")
    report = dict(verified=len(positions), main_nodes_total=int(sum(effort[positions])),
                  main_nodes_max=int(max(effort[positions])), disjoint_nodes=sum(x for x, _ in explored),
                  fixed_rival_pruned=sum(y for _, y in explored), sha256_total_regret=digest)
    out = ROOT / "partition.json"
    raw = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    if args.write:
        out.write_bytes(raw)
    else:
        require(out.read_bytes().replace(b"\r\n", b"\n") == raw, "partition summary")
    print("PASS", report)


if __name__ == "__main__":
    main()
