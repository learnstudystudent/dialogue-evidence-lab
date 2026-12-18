"""Post-hoc transfer of the two-group domains to QASPER. No corpus text is output."""
from collections import Counter
import argparse
from itertools import product
import json
from pathlib import Path
import sys
from pair_codec import Codec, capacity, bits, ternary_encode, ternary_decode

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "qasper"))
from run import iter_cases  # noqa: E402


def check(x, msg):
    if not x:
        raise AssertionError(msg)


def measurements(row):
    positions = sorted(set().union(*row["groups"]))
    by_index = {p: i for i, p in enumerate(positions)}
    groups = set(frozenset(by_index[p] for p in g) for g in row["groups"])
    minimal = {g for g in groups if not any(h < g for h in groups)}
    words = [row["lengths"][p] for p in positions]
    n = len(positions)
    check(1 <= n <= 16, "dataset max n changed; revise exhaustive test budget")
    unit_weights = [1] * n
    scenarios = [("full", unit_weights, None), ("items5", unit_weights, 5),
                 ("items10", unit_weights, 10), ("words512", words, 512),
                 ("words1024", words, 1024)]
    X = [frozenset(i for i, v in enumerate(choose) if v)
         for choose in product((0, 1), repeat=n)]
    truth = {x: any(g <= x for g in groups) for x in X}
    stats = {"shape": Counter(questions=1, n_total=n, two_masks=2 * n,
                               more_than_two_annotations=int(len(row["groups"]) > 2),
                               raw_domain=int(len(groups) <= 2), minimal_domain=int(len(minimal) <= 2),
                               two_distinct=int(len(groups) == 2), two_minimal=int(len(minimal) == 2),
                               more_than_two_distinct=int(len(groups) > 2),
                               has_unused_positions=int(len(set().union(*minimal)) < n),
                               two_minimal_with_unused_positions=int(len(minimal) == 2 and
                                                                    len(set().union(*minimal)) < n))}
    for model, family in (("raw", groups), ("minimal", minimal)):
        for tag, weights, budget in scenarios:
            dst = Counter(questions=1, over_group_limit=0, zero_word_cost=0)
            stats[model + "_" + tag] = dst
            if len(family) > 2:
                dst["over_group_limit"] += 1
                continue
            if min(weights) <= 0:
                dst["zero_word_cost"] += 1
                continue
            codec = Codec(weights, budget, model)
            rank = codec.encode(groups)
            actual = set(map(frozenset, codec.decode(rank)))
            check(codec.encode(codec.witness(rank)) == rank, "witness rank")
            queries = 0
            for x in X:
                if sum(weights[i] for i in x) > codec.budget:
                    continue
                check(any(g <= x for g in actual) == truth[x], "observed truth mismatch")
                queries += 1
            if tag == "full":
                check(codec.count == capacity(n, model), "capacity mismatch")
                if model == "raw":
                    direct = ternary_encode(n, groups)
                    check(set(map(frozenset, ternary_decode(n, direct))) == actual, "ternary mismatch")
            dst.update(eligible=1, bits=codec.width, full_bits=bits(capacity(n, model)), n_bits=n,
                       two_masks=2 * n, zero_bit_domains=int(codec.width == 0),
                       needs_over_n_bits=int(codec.width > n), queries_checked=queries,
                       observed_zero=int(not actual), observed_one=int(len(actual) == 1),
                       observed_two=int(len(actual) == 2), any_pair_possible=int(codec.pair_count > 0))
    return n, stats


def generate():
    data = {}
    for row in iter_cases():
        n, results = measurements(row)
        names = ["all", "n=" + str(n)]
        if n >= 3:
            names.append("n>=3")
            if row["workers"] >= 2:
                names.append("multi_n>=3")
        for name in names:
            target = data.setdefault(row["cohort"], {}).setdefault(name, {})
            for tag, values in results.items():
                target.setdefault(tag, Counter()).update(values)
    for cohort in data.values():
        for subset in cohort.values():
            for tag, c in subset.items():
                if tag == "shape":
                    continue
                check(c["eligible"] + c["zero_word_cost"] + c["over_group_limit"] == c["questions"],
                      "scope accounting")
                check(c["observed_zero"] + c["observed_one"] + c["observed_two"] == c["eligible"],
                      "minimal-set accounting")
                check(c["bits"] <= c["full_bits"] <= c["two_masks"], "bit bound")
    return data


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    results = generate()
    raw = (json.dumps(results, indent=2, sort_keys=True) + "\n").encode()
    path = ROOT / "observations.json"
    if args.write:
        path.write_bytes(raw)
    else:
        check(path.read_bytes().replace(b"\r\n", b"\n") == raw, "aggregate mismatch")
    for cohort in ("strict", "mixed"):
        for subset in ("all", "n>=3", "multi_n>=3"):
            c = results[cohort][subset]
            print(cohort, subset, dict(c["shape"]))
            for model in ("raw", "minimal"):
                print(model, "full, items5, items10, words512, words1024")
                for key in ("eligible", "bits", "n_bits", "two_masks", "observed_zero",
                            "needs_over_n_bits", "zero_word_cost", "queries_checked"):
                    print(key, [c[model + "_" + t][key] for t in
                                ("full", "items5", "items10", "words512", "words1024")])
    print("PASS. Compared every affordable subset to source group annotations.")


if __name__ == "__main__":
    main()
