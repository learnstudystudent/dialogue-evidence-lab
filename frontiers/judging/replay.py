"""Reproduce paired human-vote comparisons under a fixed 20% reversal budget."""
from __future__ import annotations

from collections import Counter, defaultdict
import json
import os
from pathlib import Path

for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[var] = "1"

import numpy as np
from policy import capped_conservative, capped_ties, fusion, inclusion
from source import FILES, TIE, load
from verify import verify


def counts(rows, name="votes"):
    y = np.array([getattr(r, name) for r in rows], float)
    return y/y.sum(axis=1, keepdims=True)


def features(row, left, first):
    """No second verdict, pair ID, question ID or human evaluation as model inputs."""
    la, lb = np.log1p(row.char_lengths)
    signed = la - lb
    tie = int(first == TIE)
    return [1, tie, int(first == left), int(row.key[1] == 2), abs(signed),
            (la+lb)/2 - 6, signed * ((first == 0) - (first == 1)),
            *[int((row.key[0] - 81)//10 == j) for j in range(8)]]


def matrix(rows):
    return np.array([[features(r, i, x) for i, x in enumerate(r.verdicts)] for r in rows])


def fit(train, test):
    # Both first orders of each train item get 1/2 weight. Ridge lambda=10.
    x = matrix(train).reshape(len(train)*2, -1)
    yy = counts(train)
    outcomes = []
    sign_rule = fusion(1, 1)
    for y, r in zip(yy, train):
        a, b = r.verdicts
        fused = sign_rule[a, b] @ y
        for first in (a, b):
            outcomes.append([float(a != b), fused - y[first]])
    penalties = np.eye(x.shape[1]) * 10
    penalties[0, 0] = 0
    beta = np.linalg.solve(x.T@x/2 + penalties, x.T@np.array(outcomes)/2)
    return matrix(test) @ beta


def partitions(rows, pairs):
    lookup = {p: i % 5 for i, p in enumerate(pairs)}
    groups = [((r.key[0]-81) % 5, lookup[r.key[2:]]) for r in rows]
    seen = set()
    for u, v in sorted(set(groups)):
        it = [i for i, f in enumerate(groups) if f == (u, v)]
        tr = [i for i, (q, p) in enumerate(groups) if q != u and p != v]
        for fn in (lambda k: k[0], lambda k: k[2:]):
            assert {fn(rows[i].key) for i in tr}.isdisjoint(fn(rows[i].key) for i in it)
        assert not seen.intersection(it)
        seen.update(it)
        yield u, v, tr, it
    assert len(seen) == len(rows)


def evaluate(rows, pairs):
    n = len(rows)
    eye = np.eye(3)
    strict, sign, conserve = fusion(1, 0), fusion(1, 1), fusion(0, 1)
    out = defaultdict(lambda: np.zeros((n, 3)))
    calls = defaultdict(lambda: np.zeros(n))
    checks = []
    targets = []
    for u, v, tr, it in partitions(rows, pairs):
        test = [rows[i] for i in it]
        train = [rows[i] for i in tr]
        m = len(test)
        cap = m//5
        ab = np.asarray([r.verdicts for r in test])
        first = eye[ab]
        left, right = ab.T
        raw = first.mean(axis=1)

        def save(name, probs, use):
            assert np.allclose(probs.sum(axis=1), 1) and probs.min() > -1e-12
            out[name][it] = probs
            calls[name][it] = use

        def after(name, selector, policy):
            assert selector.sum()/2 <= cap + 1e-8
            given = policy[left, right]
            p = selector[:, :, None]
            save(name, ((1-p)*first + p*given[:, None, :]).mean(axis=1), selector.mean(axis=1))

        save("one_random", raw, 0.)
        save("one_canonical", first[:, 0], 0.)
        save("one_reversed", first[:, 1], 0.)
        for tag, f in (("strict", strict), ("cancel", sign), ("conservative", conserve)):
            save("all_"+tag, f[left, right], 1.)
            after("random_"+tag, np.full((m, 2), cap/m), f)

        # Additional full-order baseline trained on disjoint prompts and model pairs.
        h = counts(train)
        ta, tb = np.array([r.verdicts for r in train]).T
        candidates = [fusion(p, q) for p in (0, 1) for q in (0, 1)]
        best = int(np.argmax([np.sum(f[ta, tb]*h) for f in candidates]))
        save("all_fit", candidates[best][left, right], 1.)
        targets.append(best)

        # Test rows decide using first visible information only.
        tie = (ab == TIE).astype(float)
        selection = inclusion(tie, cap, 0.)
        after("ties_only", selection, strict)
        after("ties_then_fill", inclusion(tie, cap), sign)
        # Post-hoc diagnostic for the conventional MT-Bench fusion target.
        decisive = inclusion(1-tie, cap, 0.)
        after("wins_only_conservative", decisive, conserve)
        estim = fit(train, test)
        after("predict_disagreement", inclusion(estim[:, :, 0], cap), sign)
        after("predict_gain", inclusion(estim[:, :, 1], cap, 0.), sign)
        d = int(np.sum(tie.sum(axis=1) == 2))
        mixed = int(np.sum(tie.sum(axis=1) == 1))
        opposed = int(np.sum((left != right) & (left != TIE) & (right != TIE)))
        stable = m - d - mixed - opposed
        expected, missed, overflow = capped_ties(d, mixed, cap)
        cexpected, cmissed, coverflow = capped_conservative(stable, opposed, mixed, cap)
        assert np.isclose(expected, selection.sum()/2)
        assert np.isclose(cexpected, decisive.sum()/2)
        tv = abs(out["all_strict"][it] - out["ties_only"][it]).sum()/2
        ctv = abs(out["all_conservative"][it] - out["wins_only_conservative"][it]).sum()/2
        assert np.isclose(tv, missed)
        assert np.isclose(ctv, cmissed)
        checks.append({"fold": [u, v], "test": m, "train": len(train), "cap": cap,
                       "double_ties": d, "mixed": mixed, "expected_misses": missed,
                       "opposed": opposed, "stable": stable,
                       "conservative_expected_misses": cmissed,
                       "conservative_overflow_probability": coverflow,
                       "overflow_probability": overflow})
    return out, calls, checks, dict(Counter(map(str, targets)))


def reweight(rows, pairs, delta):
    """Descriptive sensitivity only: frozen OOF paired differences with crossed resampling."""
    q = sorted({r.key[0] for r in rows})
    p = sorted({r.key[2:] for r in rows})
    assert set(p) <= set(pairs)
    numer = np.zeros((len(q), len(p)))
    denom = np.zeros_like(numer)
    for r, d in zip(rows, delta):
        i, j = q.index(r.key[0]), p.index(r.key[2:])
        numer[i, j] += d
        denom[i, j] += 1
    rng = np.random.default_rng(72863)
    # Common resamples for every strategy pair within the same cohort.
    uq = rng.multinomial(len(q), [1/len(q)]*len(q), size=5000)
    vp = rng.multinomial(len(p), [1/len(p)]*len(p), size=5000)
    rep = np.sum((uq@numer) * vp, axis=1)/np.sum((uq@denom) * vp, axis=1)
    by_pair = numer.sum(axis=0)/denom.sum(axis=0)
    return {"delta": float(np.mean(delta)), "crossed_p025_p975": list(np.quantile(rep, [.025, .975])),
            "pair_deltas": {" / ".join(k): float(d) for k, d in zip(p, by_pair)},
            "pairs_positive": int(np.sum(by_pair > 1e-10)),
            "pairs_negative": int(np.sum(by_pair < -1e-10))}


def groups(rows, human, scores):
    result = {}
    for kind in ("same_win", "double_tie", "mixed", "opposed"):
        def tag(v):
            if v[0] == v[1]:
                return "double_tie" if v[0] == TIE else "same_win"
            return "mixed" if TIE in v else "opposed"
        ix = [i for i, r in enumerate(rows) if tag(r.verdicts) == kind]
        if ix:
            result[kind] = {"n": len(ix), "human_tie": float(human[ix, TIE].mean()),
                            "accuracy": {k: float(s[ix].mean()) for k, s in scores.items()}}
    return result


def cohort(rows, pairs):
    out, calls, folds, selected = evaluate(rows, pairs)
    h = counts(rows)
    hu = counts(rows, "unique_votes")
    turn = np.array([r.key[1] for r in rows])
    weights = np.array([sum(r.votes) for r in rows])
    scores = {k: (p*h).sum(axis=1) for k, p in out.items()}
    report = {}
    for k, p in out.items():
        s = scores[k]
        report[k] = {"per_key": float(s.mean()), "per_vote": float(np.average(s, weights=weights)),
                     "unique_people_per_key": float(np.sum(p*hu, axis=1).mean()),
                     "turn_1": float(s[turn == 1].mean()), "turn_2": float(s[turn == 2].mean()),
                     "extra_calls": float(calls[k].sum()), "tie_rate": float(p[:, TIE].mean()),
                     "human_tie_recall": float(p[:, TIE]@h[:, TIE]/h[:, TIE].sum())}
    comparisons = {}
    for a, b in [("ties_only", "one_random"), ("ties_only", "random_strict"),
                 ("ties_only", "all_strict"), ("ties_only", "all_cancel"),
                 ("ties_only", "all_fit"), ("ties_then_fill", "random_cancel"),
                 ("ties_then_fill", "ties_only"), ("predict_gain", "ties_only"),
                 ("predict_disagreement", "random_cancel"), ("predict_gain", "random_cancel"),
                 ("wins_only_conservative", "random_conservative"),
                 ("predict_gain", "all_conservative")]:
        comparisons[a+" - "+b] = reweight(rows, pairs, scores[a]-scores[b])
    stable = [i for i, r in enumerate(rows) if r.verdicts[0] == r.verdicts[1]]
    mismatch = 1 - scores["one_random"]
    stable_share = float(mismatch[stable].sum()/mismatch.sum())
    return {"comparisons": len(rows), "votes": int(weights.sum()),
            "unique_person_votes": sum(sum(r.unique_votes) for r in rows),
            "prompt_count": len({r.key[0] for r in rows}),
            "pair_count": len({r.key[2:] for r in rows}),
            "stable_share_of_single_mismatch": stable_share,
            "human_tie_rate": float(h[:, TIE].mean()), "budget": sum(f["cap"] for f in folds),
            "all_fit_choices": selected, "strategies": report, "folds": folds,
            "marginal_tv_ties_only_vs_all_strict": float(abs(out["ties_only"]-out["all_strict"]).sum()/2/len(rows)),
            "marginal_tv_wins_only_vs_conservative": float(abs(out["wins_only_conservative"]-out["all_conservative"]).sum()/2/len(rows)),
            "differences": comparisons, "strata": groups(rows, h, scores)}


def repeats(data, common, pairs):
    old, new = ([r for r in data[version] if r.key in common] for version in ("earliest", "later"))
    assert all(a.key == b.key and a.votes == b.votes for a, b in zip(old, new))
    changed = sum(x != y for a, b in zip(old, new) for x, y in zip(a.verdicts, b.verdicts))
    cross = sum(x != y for a, b in zip(old, new) for x, y in zip(a.verdicts, b.verdicts[::-1]))
    same_run = sum(r.verdicts[0] != r.verdicts[1] for r in old+new)
    return {"paired_keys": len(common), "changed_ordered_calls": changed,
            "swapped_between_batches": cross, "swapped_within_batches": same_run,
            "earliest": cohort(old, pairs), "later": cohort(new, pairs)}


def run():
    audit, data = load()
    assert audit["earliest_fused_differences"] == 0
    assert len(data["earliest"]) == 1803 and len(data["later"]) == 678
    pairs = sorted({r.key[2:] for r in data["earliest"]})
    common = set(r.key for r in data["earliest"]) & set(r.key for r in data["later"])
    assert data["same_prompt_keys"] <= common
    return {"sources": FILES, "audit": audit, "checks": verify(),
            "primary": cohort(data["earliest"], pairs),
            "repeat": repeats(data, common, pairs),
            "repeat_identical_visible_prompt": repeats(data, data["same_prompt_keys"], pairs)}


def tidy(obj):
    if isinstance(obj, float):
        return round(obj, 12)
    if isinstance(obj, dict):
        return {k: tidy(v) for k, v in obj.items()}
    if isinstance(obj, (tuple, list)):
        return [tidy(v) for v in obj]
    return obj


if __name__ == "__main__":
    results = tidy(run())
    dest = Path(__file__).with_name("results.json")
    dest.write_text(json.dumps(results, indent=2, sort_keys=True, ensure_ascii=False,
                               allow_nan=False)+"\n", encoding="utf-8", newline="\n")
    print(dest)
    for k, stats in results["primary"]["strategies"].items():
        print(f'{k:24s} {stats["per_key"]:8.4%}  reversals={stats["extra_calls"]:8.2f}')

