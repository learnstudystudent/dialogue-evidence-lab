"""Read only numerical MultiDoc2Dial matrices. Independently test full-size selections."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
import numpy as np
from oracle import Transport, quantile_matching, require

ROOT = Path(__file__).resolve().parent
DEC = ROOT.parent / "decision"
CACHE = DEC / ".cache"
sys.path.insert(0, str(ROOT.parent / "decision_review"))
from verify import four_state, independent_items  # separately audited decoder
sys.path.insert(0, str(ROOT.parent / "robust"))
from endpoints import Endpoints  # target under test


def inputs():
    ref = json.loads((DEC / "results.json").read_bytes())
    for fold in range(4):
        with np.load(CACHE / f"validation_{fold}.npz", allow_pickle=False) as f:
            meta = f["meta"]
            grid = f["grid"]
        order = np.argsort(meta[:, 7], kind="stable")
        # Choose by candidate count only, before using scores or labels.
        heavy = set(map(int, order[[0, len(order) // 40, len(order) // 2]]))
        lp_sample = heavy | set(map(int, order[::max(1, len(order) // 8)]))
        group, item = [np.load(CACHE / f"score_{fold}_{fold}_{k}.npy", allow_pickle=False) for k in "gi"]
        for task, score in zip("gi", (group, item)):
            expected = ref["training"]["folds"][str(fold)]["scores"][str(fold) + task]
            require(sha256(score.astype("<i8").tobytes()).hexdigest() == expected, "numerical score hash")
        p = q = 0
        for j, row in enumerate(meta):
            n = int(row[7])
            run = grid[p:p+n, 0]
            w = np.zeros((n, 3), np.int64)
            at = q
            for right, r in enumerate(run):
                w[right, :r] = group[at:at+r]
                at += r
            sample = 2 if j in heavy else int(j in lp_sample)
            yield (fold, sample, w, grid[p:p+n, 1].astype(np.int64), np.r_[run[1:] == 1, True],
                   item[p:p+n], int(row[6]), grid[p:p+n, 2], int(row[3]))
            p += n
            q = at
        require(p == len(item) and q == len(group), "output alignment")


def joint(w, cut):
    n = len(w)
    start = np.zeros(n, np.int64)
    end = np.zeros(n, np.int64)
    per_item = np.zeros(n, np.int64)
    for i in range(n):
        for j in range(min(3, i + 1)):
            z = w[i, j]
            if z:
                require(not cut[i-j:i].any(), "source crosses break")
                start[i-j] += z
                end[i] += z
                per_item[i-j:i+1] += z
    require(start.sum() == end.sum() == w.sum() > 0, "positive total mass")
    fifo = np.zeros_like(w)
    for (left, right), amount in quantile_matching(start, end).items():
        require(0 <= right - left < 3 and not cut[left:right].any(), "FIFO support")
        fifo[right, right - left] = amount
    return start, end, per_item, fifo


def choose(w, fifo, per_item, item, costs, cap):
    c = costs.copy()
    if cap is None or int(sum(sorted(c, reverse=True)[:10])) <= cap:
        cap = 0
        c[:] = 0
    l, _ = four_state(fifo, c, 10, cap)
    d, _ = four_state(w, c, 10, cap)
    m, _ = independent_items(per_item, c, 10, cap)
    i, _ = independent_items(item, c, 10, cap)
    return {"L": l, "D": d, "M": m, "I": i}


def score(w, x):
    keep = np.r_[0, np.cumsum(x)]
    out = 0
    for width in (1, 2, 3):
        out += int(w[width-1:, width-1][keep[width:] - keep[:-width] == width].sum())
    return out


def sample_check(fold, sample, start, end, cut, costs, cap, masks, fifo, record):
    a = Transport(start, end, cut, 3)
    law = Endpoints(start, end, cut)
    require(np.array_equal(a.from_table(law.base), a.from_table(fifo)), "FIFO agreement")
    n = len(start)
    for name, x in masks.items():
        y = masks["L"] if name != "L" else masks["I"]
        low, high = a.pair(x, y)
        require(law.bounds(x, y) == (low, high), "numerical LP bounds")
        v = a.from_table(law.witness(x, y))
        require(int(v @ (a.coverage(x) - a.coverage(y))) == high, "numerical LP upper witness")
        cert = law.regret(x, costs, 10, cap)
        z = a.from_table(cert.witness)
        require(a.feasible(cert.rival, costs, 10, cap), "rival constraints")
        require(int(z @ (a.coverage(cert.rival) - a.coverage(x))) == cert.regret, "regret witness")
        require(a.lp(a.coverage(cert.rival) - a.coverage(x))[0] == cert.regret, "conditional LP")
        record["candidate_pair_bounds"] += 1
        record["regret_conditional_lp"] += 1
        if sample == 2 and cap is not None:
            optimum, y2, _ = a.adversary(x, costs, 10, cap)
            require(optimum == cert.regret, "MIP exact regret")
            record["independent_mip_regret"] += 1
    if sample == 2 and cap is not None:
        optimum, x, rounds = a.minimax(costs, 10, cap, masks["L"])
        require(law.regret(x, costs, 10, cap).regret == optimum, "MIP minimax witness")
        result = dict(fold=fold, positions=n, max_words=int(cap), max_items=10, rounds=rounds,
                      total=a.total, minimax=optimum,
                      fixed={t: law.regret(z, costs, 10, cap).regret for t, z in masks.items()})
        print("PASS minimax", fold, n, "positions", rounds, "cut rounds", flush=True)
        record["minimax_examples"].append(result)


def run(smoke=False):
    published = json.loads((ROOT.parent / "robust" / "results.json").read_bytes())
    result = dict(candidate_pair_bounds=0, regret_conditional_lp=0, independent_mip_regret=0,
                  minimax_examples=[])
    tags = ("cap_F_words", "ten")
    data = {tag: {name: [] for name in "LDMI"} for tag in tags}
    same = {tag: 0 for tag in tags}
    total = 0
    indices = []
    for index, entry in enumerate(inputs()):
        fold, sample, w, costs, cut, item, cap, y, ngold = entry
        if smoke and sample != 2:
            continue
        if sample == 2:
            indices.append(index)
        start, end, per_item, fifo = joint(w, cut)
        total += 1
        for tag, budget in zip(tags, (cap, None)):
            masks = choose(w, fifo, per_item, item, costs, budget)
            same[tag] += int(np.array_equal(masks["L"], masks["D"]))
            for name, x in masks.items():
                require(x.sum() <= 10 and (budget is None or int(x @ costs) <= budget), "selection")
                data[tag][name].append([int(x @ y == ngold), int(x @ costs),
                                        score(fifo, x) / int(w.sum()), score(w, x) / int(w.sum())])
            if sample:
                sample_check(fold, sample, start, end, cut, costs, budget, masks, fifo, result)
    # First finish every independent solve, then read the comparison target only once.
    examples = result.pop("minimax_examples")
    require(len(examples) == len(indices) == 12, "sample size")
    answers = np.asarray([(r["total"], r["minimax"]) for r in examples], dtype="<i8")
    independent_digest = sha256(answers.tobytes()).hexdigest()
    print("Independent sample result hash", independent_digest, flush=True)
    with np.load(ROOT.parent / "minimax" / ".cache" / "held_out.npz", allow_pickle=False) as z:
        target = np.column_stack((z["totals"][indices], z["scores"][indices, 0, 3]))
        require(np.array_equal(answers, target), "minimax numerical cross-check")
        nodes = z["nodes"][indices, 0]
    result["minimax_summary"] = dict(
        matches=len(examples), sha256_total_regret=independent_digest,
        max_nodes=int(max(nodes)), nodes_seen=int(sum(nodes)),
        min_positions=min(x["positions"] for x in examples), max_positions=max(x["positions"] for x in examples),
        sum_rounds=sum(x["rounds"] for x in examples), max_rounds=max(x["rounds"] for x in examples),
        lower_regret_than={tag: sum(x["minimax"] < x["fixed"][tag] for x in examples) for tag in "LDMI"})
    if smoke:
        return result
    require(total == 3766, "validation denominator")
    for tag in tags:
        p = published[tag]
        require(same[tag] == p["same_L_D"], "L and D agreement")
        result[tag] = dict(turns=total, same_L_D=same[tag], rules={})
        for name, rows in data[tag].items():
            values = np.asarray(rows)
            hit, cost = values[:, :2].sum(axis=0).astype(np.int64)
            worst, nominal = values[:, 2:].mean(axis=0).round(9)
            ref = p["rules"][name]
            require(hit == ref["hits"] and cost == ref["total_cost"], "observed hit or cost")
            require(worst == ref["worst"]["mean"] and nominal == ref["nominal"]["mean"], "mean scores")
            result[tag]["rules"][name] = dict(hits=int(hit), total_cost=int(cost), mean_worst=float(worst),
                                               mean_nominal=float(nominal))
    return result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--smoke", action="store_true")
    args = ap.parse_args()
    report = run(args.smoke)
    if not args.smoke:
        raw = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
        path = ROOT / "actual.json"
        if args.write:
            path.write_bytes(raw)
        else:
            require(path.read_bytes().replace(b"\r\n", b"\n") == raw, "saved aggregate mismatch")
    print("PASS full-size numerical checks", report["candidate_pair_bounds"], report["independent_mip_regret"])


if __name__ == "__main__":
    main()
