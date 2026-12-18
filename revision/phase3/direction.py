"""Post-hoc direction audit. Frozen case-level predictions and labels are read only.

python -B -X utf8 -m phase3.direction        # verify the saved audit
python -B -X utf8 -m phase3.direction --write  # regenerate only this report
"""
from collections import Counter
from itertools import product, combinations
import argparse
import json
from hashlib import sha256

from engine.provenance import profile
from engine.separator import separate, world
from phase3.score import OUT, check, read
from phase3.confirm_experiment import MODELS, settings, closest, fails, confirm

CATEGORIES = ("same", "wrong_target_now", "target_later", "other_now",
              "other_later", "record_only", "should_ask", "no_table")
RULES = ("mentions", "evidence", "double", "discrepancy")


def responses(b, parents, pins, updates):
    """Independent exact integer oracle, no compiled effects or graph library."""
    y = {**pins, **updates}
    def evaluate(j):
        if j not in y:
            y[j] = b[j] + sum(a * (evaluate(i) - b[i])
                              for i, a in parents.get(j, {}).items() if a)
        return y[j]
    return tuple(evaluate(k) for k in b)


def configurations(b, alphabet=(None, 0, 1)):
    for xs in product(alphabet, repeat=len(b)):
        yield {k:v for k, v in zip(b, xs) if v is not None}


def small():
    counts = Counter()
    # Every topologically ordered signed ternary DAG of sizes 1..3, all
    # nonempty target subsets, all pin tables and all common overwrites.
    for n in range(1, 4):
        b = dict(zip(("z", "a", "u"), (2, 0, -1)[:n]))
        edges = list(combinations(b, 2))
        pins = list(configurations(b, (None, 0, 2)))
        for weights in product((-1, 0, 1), repeat=len(edges)):
            par = {k:{} for k in b}
            for (i,j), w in zip(edges, weights):
                par[j][i] = w
            table = [[responses(b, par, p, u) for u in configurations(b)] for p in pins]
            counts["graphs"] += 1
            counts["direct_evaluations"] += len(pins)**2
            for mask in range(1, 2**n):
                idx = [i for i in range(n) if mask & (1 << i)]
                ts = [list(b)[i] for i in idx]
                key2row, row2key = {}, {}
                for p, line in zip(pins, table):
                    key = profile(b, par, p, ts)
                    row = tuple(out[i] for out in line for i in idx)
                    check(key2row.setdefault(key, row) == row, "false equivalence")
                    check(row2key.setdefault(row, key) == key, "missed equivalence")
                counts["target_sets"] += 1
                counts["ordered_pairs"] += len(pins)**2
                counts["equivalence_classes"] += len(key2row)
    return dict(counts)


def classify(x, gold, r, counts):
    b, par, target = x["values"], x["parents"], x["target"]
    p, q = r["draft"], gold
    if not isinstance(p, dict):
        return "no_table", {}
    if not isinstance(q, dict):
        return "should_ask", {}
    counts["comparable_tables"] += 1
    if p == q:
        check(r["posthoc"] == "same_table")
        return "same", {}
    # Never infer truth with profile(). We compare two given hypotheses here.
    left, right = (world(b, par, z) for z in [p, q])
    diff = {}
    t = list(b).index(target)
    responses0 = [responses(b, par, z, {}) for z in (p, q)]
    for i,k in enumerate(b):
        if responses0[0][i] != responses0[1][i]:
            diff[k] = [v[i] for v in responses0]
    eq = [True, True]
    for u in configurations(b):
        a, c = (responses(b, par, z, u) for z in (p, q))
        eq[0] &= a[t] == c[t]
        eq[1] &= a == c
        counts["overwrite_comparisons"] += 1
    for i, targets in enumerate([[target], list(b)]):
        same = profile(b, par, p, targets) == profile(b, par, q, targets)
        check(same == eq[i] == (separate(left, right, targets) is None),
              f"disagreement on {x['id']}")
    expected = "invisible" if eq[0] else "now" if target in diff else "future"
    check(r["posthoc"] == expected)
    if target in diff:
        return "wrong_target_now", diff
    if not eq[0]:
        return "target_later", diff
    if diff:
        return "other_now", diff
    if not eq[1]:
        return "other_later", diff
    for k in p.keys() | q.keys():
        if p.get(k) != q.get(k):
            check(not any(par.get(k, {}).values()) and p.get(k,b[k]) == q.get(k,b[k]),
                  "non-root discrepancy cannot be permanently invisible to all fields")
    return "record_only", diff


def exposed(x, d, menu, fixed):
    """One remaining candidate that can change the protected target at k=1?"""
    b, parents = x["values"], x["parents"]
    j = list(b).index(x["target"])
    future = [{}] + [{i:v} for i in b for v in (0, 1)]
    nominal = [responses(b, parents, d, u)[j] for u in future]
    active = [i for i in menu if i not in fixed and menu[i]]
    for vals in product(*[(d.get(i), *menu[i]) for i in active]):
        p = d.copy()
        for i,v in zip(active, vals):
            if v is None:
                p.pop(i, None)
            else:
                p[i] = v
        if any(responses(b, parents, p, u)[j] != y for u,y in zip(future, nominal)):
            return True
    return False


def result():
    xs, ys = read("inputs"), read("gold")
    raw = (OUT/"mandarin_cases.jsonl").read_bytes()
    cases = list(map(json.loads, raw.splitlines()))
    check(len(cases) == len(xs) == len({c["id"] for c in cases}))
    scores = json.loads((OUT/"mandarin.json").read_bytes())
    models = {}
    hidden = []
    allcounts = Counter()
    for m, ref in scores["models"].items():
        counts = Counter({k:0 for k in CATEGORIES})
        unclear = Counter({"empty":0,"nonempty":0,"invalid":0,"asked":0})
        rules = {k:Counter() for k in RULES}
        for c in cases:
            r = c["runs"][m]
            x, y = xs[c["id"]], ys[c["id"]]
            check(y["edits"] == c["gold"] and c["instruction"] == x["edit"])
            cat, diff = classify(x, y["edits"], r, allcounts)
            counts[cat] += 1
            if y["edits"]=="?":
                if isinstance(r["draft"],dict):
                    unclear["nonempty" if r["draft"] else "empty"] += 1
                else:
                    unclear["asked" if r["draft"]=="?" else "invalid"] += 1
            h = cat in {"target_later","other_now","other_later","record_only"}
            check(h == r["hidden"])
            if h:
                hidden.append({"id":c["id"],"group":c["group"],"model":m,
                               "category":cat,"numerical_diff_now_draft_gold":diff,
                               "missing":r["missing"],"extra":r["extra"],
                               "wrong_value":r["wrong_value"]})
            if cat != "no_table":
                for k in RULES:
                    if r["flags"][k]:
                        rules[k]["fp" if r["correct"] else "tp"] += 1
                        rules[k]["hidden_detected"] += int(h)
                        rules[k]["reviewed"] += 1
        for k in RULES:
            for key in ("fp", "tp", "hidden_detected", "reviewed"):
                check(rules[k][key] == ref["policies"][k][key])
        check(sum(counts.values())==len(xs))
        check(counts["same"] == ref["good_tables"])
        check(counts["no_table"] + ref["tables"] == len(xs))
        check(sum(unclear.values())==24 and unclear["nonempty"]+unclear["empty"]==counts["should_ask"])
        models[m] = {"disjoint_counts":dict(counts), "policies":rules, "ambiguous":dict(unclear),
                     "exact":ref["exact"],"target_or_ask_correct":ref["target_correct"]}
    comparison = {}
    confirmations = [json.loads(line) for line in
                     (OUT/"confirmation_cases.jsonl").read_bytes().splitlines()]
    byid = {c["id"]:c for c in cases}
    q05 = read("qwen05")
    for model in MODELS:
        selected = [z for z in confirmations if z["nominal"] == model]
        eligible = {c["id"] for c in cases if isinstance(c["gold"], dict)
                    and isinstance(c["runs"][model]["draft"], dict)}
        check(len(selected) == len(eligible) and {s["id"] for s in selected} == eligible)
        strong, solver = Counter(), Counter()
        policy = {k:Counter() for k in ("direct","missing","missing_disputed","recompute")}
        paired = []
        fixed, broken = [], []
        for z in selected:
            i = z["id"]
            c = byid[i]
            d = c["runs"][model]["draft"]
            # Same strong view as in confirm_experiment.trial: no new calls.
            pool = [c["runs"][m]["draft"] for m in MODELS]+[c["source"], q05[i]["baseline"]]
            menu = settings(xs[i], d, pool)
            check({k:list(v) for k,v in menu.items()} == z["menu"])
            candidate = c["runs"]["q40_compact"]["draft"]
            check(isinstance(candidate, dict) and candidate in pool)
            for k,v in candidate.items():
                check(d.get(k) == v or v in menu[k])
            behavior = fails(closest(xs[i], candidate, c["gold"]), 1)
            ref = z["budgets"]["1"]["methods"]["recompute"]
            # Same nominal draft, same product menu, same noiseless field replies.
            # All simple choices for each sample are independent of the reference.
            missing = {j for j in xs[i]["names"] if j in xs[i]["edit"] and j not in d}
            restricted = missing.intersection(z["disputed"])
            trace = z["budgets"]["1"]["rounds"]
            replay = {j for part in trace for j in part}
            fields = {"direct":set(),"missing":missing,
                      "missing_disputed":restricted,"recompute":replay}
            one = {}
            for name, chosen in fields.items():
                repaired = confirm(d, chosen, c["gold"])
                metrics = dict(questions=len(chosen), sessions=int(bool(chosen)),
                         wrong_table=int(repaired != c["gold"]),
                         wrong_behavior=int(fails(closest(xs[i], repaired, c["gold"]),1)),
                         exposed=int(exposed(xs[i], repaired, menu, chosen)))
                if name == "recompute":
                    check(all(metrics[k] == v for k,v in ref.items()))
                    check(metrics["exposed"] == 0)
                policy[name].update(metrics)
                one[name] = {**metrics,"fields":sorted(chosen)}
            paired.append(dict(id=i, policies=one))
            err = int(candidate != c["gold"])
            strong.update(questions=0,wrong_behavior=int(behavior),wrong_table=err)
            solver.update(ref)
            if err and not ref["wrong_table"]:
                fixed.append(i)
            if not err and ref["wrong_table"]:
                broken.append(i)
        comparison[model] = dict(n=len(selected),direct_q40_compact=strong,recompute=solver,
                                 only_direct_wrong_table=fixed,only_recompute_wrong_table=broken,
                                 same_draft_controls=policy, same_draft_cases=paired)
    return {"basis":"post-hoc, same 120 items across six correlated settings",
            "case_sha256":sha256(raw).hexdigest(), "exhaustive_small":small(),
            "verification":dict(allcounts),"models":models,"hidden":hidden,
            "reuse_existing_candidate_k1":comparison}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write",action="store_true")
    args = ap.parse_args()
    res = result()
    path = OUT/"direction.json"
    content = (json.dumps(res, ensure_ascii=False, sort_keys=True, indent=2)+"\n").encode()
    if args.write:
        path.write_bytes(content)
    check(path.read_bytes() == content, "audit changed")
    for m, row in res["models"].items():
        print(m, row["disjoint_counts"])
    print("PASS",res["verification"],res["exhaustive_small"])
