"""All-turn, held-out, ten-item and F-word-cap verification of disjoint search."""
from pathlib import Path
from hashlib import sha256
from time import perf_counter
import argparse
import json
import numpy as np
from actual import inputs, joint
from oracle import Transport, require
from partition import solve

ROOT = Path(__file__).resolve().parent


def statistics(x):
    return dict(total=int(x.sum()), mean=round(float(x.mean()), 8), maximum=int(x.max()),
                med_p90_p95_p99=np.percentile(x, [50, 90, 95, 99]).round(6).tolist(),
                zero=int((x == 0).sum()))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    out = []
    start = perf_counter()
    for _, _, w, costs, cut, _, cap, _, _ in inputs():
        s, e, _, fifo = joint(w, cut)
        a = Transport(s, e, cut)
        value, nodes, pruned = solve(a, fifo, costs, cap, independent_mip=False)
        out.append((a.total, value, nodes, pruned))
        if len(out) % 500 == 0:
            print("Independently solved", len(out), "turns", round(perf_counter() - start, 2), "s", flush=True)
    values = np.asarray(out, dtype="<i8")
    digest = sha256(values[:, :2].tobytes()).hexdigest()
    print("All-turn digest", digest, flush=True)
    require(len(out) == 3766, "denominator")
    with np.load(ROOT.parent / "minimax" / ".cache" / "held_out.npz", allow_pickle=False) as z:
        target = np.column_stack((z["totals"], z["scores"][:, 0, 3]))
        original = z["nodes"][:, 0]
    require(np.array_equal(values[:, :2], target), ("integer mismatch", int(np.sum(values[:, 1] != target[:, 1]))))
    nodes = values[:, 2]
    info = dict(matches=len(nodes), sha256_total_regret=digest, original=statistics(original),
                disjoint=statistics(nodes), fixed_rival_pruned=int(values[:, 3].sum()),
                fewer_nodes=int((nodes < original).sum()), more_nodes=int((nodes > original).sum()),
                no_change=int((nodes == original).sum()))
    path = ROOT / "partition_all.json"
    raw = (json.dumps(info, indent=2, sort_keys=True) + "\n").encode()
    if args.write:
        path.write_bytes(raw)
    else:
        require(path.read_bytes().replace(b"\r\n", b"\n") == raw, "all-turn summary")
    print("PASS", info)


if __name__ == "__main__":
    main()
