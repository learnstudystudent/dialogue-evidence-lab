"""Black-box regression for engine.risk, separate from the independent check.py."""
import json
import sys
from itertools import product
from math import inf
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from engine.risk import calibration_risk, resolve, bottleneck
from engine.marked import Catalogue, replacement


def simulate(base, parents, targets, plan, future):
    pins = {**plan, **future}
    vals = {}
    for i in base:
        vals[i] = pins.get(i)
        if vals[i] is None:
            vals[i] = base[i] + sum(w * (vals[p] - base[p]) for p, w in parents[i].items())
    return {i: vals[i] for i in targets}


def menu(offers, k):
    for choices in product(*([{}] + [{i: act} for act in vs] for i, vs in offers.items())):
        merged = {i: v for row in choices for i, v in row.items()}
        if k is None or len(merged) <= k:
            yield merged


def replay_examples():
    base = dict.fromkeys("SB123JZ", 0)
    seq = (("S", 1, {}, None), ("B", -1, {"S": 1}, 8),
           ("1", 1, {}, 99), ("2", 0, {"1": 1}, 99), ("3", 0, {"2": 1}, 99),
           ("J", 0, {"B": 1, "3": 1}, 99), ("Z", 0, {"J": 1}, 2))
    acts = [replacement(i, i, private=s is not None, at_base=c, parents=w, price=0)
            for i, c, w, s in seq]
    cat = Catalogue(base, {}, ["Z"], acts)
    result = bottleneck(cat, {i: s for i, _, _, s in seq if s is not None}, 1)
    assert result.score == 2 and result.example.chain == ("B", "J", "Z")
    # One-off confirmation would fail here. The human answer is not a representative pin.
    seen = []
    def reply(i):
        seen.append(i)
        return {"a": -12, "b": None}[i]
    result = resolve({"a": 0, "b": 0}, {"b": {"a": 1}}, ["b"], {"a": 0, "b": 0},
                     {}, {"a": 0, "b": 0}, 0, reply, k=0)
    assert seen == ["b", "a"] and result["outputs"] == {"b": -12}
    return "ok"


def regression(count=120, seed=10281):
    rng = Random(seed)
    runs = queries = checks = safe = 0
    for trial in range(count):
        names = list("abcde"[:1 + trial % 5])
        base = {i: rng.randrange(-3, 4) for i in names}
        parents = {i: {p: rng.choice([-2, -1, 1, 2]) for p in names[:j] if rng.randrange(2)}
                   for j, i in enumerate(names)}
        targets = names[-1 - rng.randrange(len(names)):]
        def pins():
            return {i: rng.choice([-4, 0, 1, 5]) for i in names if rng.randrange(2)}
        draft, truth = pins(), pins()
        offers = {i: [None, rng.choice([-3, 0, 9])] for i in names if rng.randrange(2)}
        scores = {i: rng.randrange(3) for i in names}
        costs = {i: rng.randrange(4) for i in names}
        k = rng.choice([None, 0, 1, 2])
        future = list(menu(offers, k))
        def view(plan):
            return [simulate(base, parents, targets, plan, u) for u in future]
        gold = view(truth)
        err = {i: [draft.get(i)] for i in names if draft.get(i) != truth.get(i)}
        expected = -inf
        for patch in menu(err, None):
            if patch and view({**truth, **patch}) != gold:
                expected = max(expected, min(scores[i] for i in patch))
        result = calibration_risk(base, parents, targets, draft, truth, offers, scores, k)
        assert result.score == expected
        assert (expected == -inf) == (result.example is None)
        if result.example is not None:
            assert result.example.candidate != result.example.nominal
        for q in (-inf, 0, 1, 2, inf):
            asked = []
            def reply(i):
                assert scores[i] <= q and i not in asked
                asked.append(i)
                return truth.get(i)
            out = resolve(base, parents, targets, draft, offers, scores, q, reply, k=k, costs=costs)
            assert out["cost"] == sum(costs[i] for i in asked)
            hybrid = {i: draft.get(i) if scores[i] > q else truth.get(i) for i in names}
            actual = view(out["draft"])
            assert actual == view(hybrid)
            assert actual[0] == out["outputs"]
            if expected <= q:
                assert actual == gold
                safe += 1
            runs += 1
            queries += len(asked)
            checks += len(future)
    return dict(graphs=count, seed=seed, deployments=runs, questions=queries,
                future_replays=checks, robust_event_deployments=safe)


if __name__ == "__main__":
    print(json.dumps(dict(examples=replay_examples(), black_box=regression()), indent=2))
