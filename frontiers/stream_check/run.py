"""Read the same fixed public file as ../streaming, in memory only."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from math import expm1
from pathlib import Path
from urllib.request import urlopen

from water import FAST, SLOW, Exact, Q, WaterDisplay, compare, replay, water_level
from experiment import URL, DIGEST

RESULT = Path(__file__).with_name("summary.json")


def unit_checks():
    checked = 0
    # Different reference computation: bisect the literal inequality in Algorithm 1.
    for n in range(7):
        for old in combinations_with_replacement((Q(0), Q(1, 4), Q(1, 2), Q(1),
                                                  Q(3, 2), None), n):
            lo, hi = 0., 1.
            vals = [1. if x is None else float(x) / expm1(1) for x in old]
            for _ in range(60):
                q = (lo + hi) / 2
                if sum(max(q - x, 0.) for x in vals) <= q + 1 / expm1(1):
                    lo = q
                else:
                    hi = q
            h = water_level(tuple(x for x in old if x is not None))
            assert abs(lo - (1 if h is None else float(h) / expm1(1))) < 1e-12
            checked += 1
    def obs(times, phrases):
        return tuple((t*1000, tuple(s), i == len(times)-1)
                     for i, (t, s) in enumerate(zip(times, phrases)))
    short = obs((0, 10, 20, 250), ("x", "ay", "abx", "abx"))
    long = obs((0, 10, 20, 230, 500), ("x", "ay", "abx", "abxpq", "abxpq"))
    assert compare(short)[1]["violations"] == Exact(1, 1)
    assert compare(long)[1]["violations"] == Exact(3, -1)
    for t in (Q(0), Q(1, 2), Q(3, 4), Q(1)):
        prefix = lambda trace: [f for f in replay(trace, WaterDisplay(t)) if f.t <= 220000]
        assert prefix(short) == prefix(long)
    # Two ordinary words due together: the second can release both on this tick.
    batch = obs((0, 10, 20, 250), ("x", "ay", "abxp", "abxp"))
    _, exp, cost, _ = compare(batch)
    assert exp["violations"] == Exact(2, 0) and cost == Exact(3, -1)
    return checked


def collect(path):
    if path:
        data = path.read_bytes()
    else:
        with urlopen(URL, timeout=45) as stream:
            data = stream.read(6_000_000)
    if sha256(data).hexdigest() != DIGEST:
        raise ValueError("raw file checksum mismatch")
    kept, seen = defaultdict(dict), defaultdict(set)
    for line in data.splitlines():
        r = json.loads(line)
        assert r["source"] == "fleurs-human" and r["mode"] == "transcribe"
        assert r["params"]["model"] == "saaras:v3-realtime"
        assert r["params"]["stream_type"] == "balanced" and not r["errors"]
        sd, uid = r["silence_duration_ms"], r["utterance_id"]
        assert uid not in seen[sd]
        seen[sd].add(uid)
        events = [e for e in r["events"] if e["event"] in (
            "transcript.partial", "transcript.final")]
        if sum(e["event"] == "transcript.final" for e in events) > 1:
            continue
        assert len(events) >= 2 and events[-1]["event"] == "transcript.final"
        assert len({e["utterance_idx"] for e in events}) == 1
        trace = tuple((round(e["t_ms"]*1000), tuple(e["text"].split()),
                       e["event"] == "transcript.final") for e in events)
        assert all(a[0] < b[0] for a, b in zip(trace, trace[1:]))
        kept[sd][uid] = (r["lang_tag"], len(trace[-1][1]), compare(trace))
    assert set(seen) == {150, 200, 300, 500} and all(v <= seen[500] for v in seen.values())
    return kept, seen


def panel(cases):
    finals = sum(n for _, n, _ in cases)
    totals = defaultdict(Counter)
    pair = {p: Counter() for p in ("deadline", "matching", "offline")}
    expected = defaultdict(Exact)
    cover = Exact()
    pieces = 0
    for _, _, (plain, exp, cost, count) in cases:
        for name, counts in plain.items():
            totals[name].update(counts)
            a, b = exp["violations"], Exact(counts["violations"], 0)
            pair[name]["equal" if a == b else "lower" if a.leq(b) else "higher"] += 1
        for k, v in exp.items():
            expected[k] += v
        pieces += count
        cover += cost
    totals["water"] = {k: v.number() for k, v in expected.items()}
    policies = {}
    for p, z in totals.items():
        policies[p] = {k: round(v, 6) for k, v in z.items() if k != "delay_us"}
        policies[p]["mean_final_delay_ms"] = round(z["delay_us"] / (1000 * finals), 6)
    return dict(streams=len(cases), final_words=finals, integrated_intervals=pieces,
                policies=policies, expected_cover=round(cover.number(), 6),
                exact_cover=cover.coefficients(),
                exact_water={k: x.coefficients() for k, x in expected.items()},
                water_vs={p: {k: c[k] for k in ("lower", "equal", "higher")}
                          for p, c in pair.items()})


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    parser = ArgumentParser()
    parser.add_argument("--input", type=Path, help="local upstream log with matching SHA-256")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--test-only", action="store_true")
    args = parser.parse_args()
    n = unit_checks()
    print("verified", n, "water-level cases, common-history fork and simultaneous deadlines")
    if args.test_only:
        return
    kept, seen = collect(args.input)
    common = set.intersection(*(set(items) for items in kept.values()))
    strata = {str(d): panel(list(group.values())) for d, group in sorted(kept.items())}
    result = dict(source_url=URL, sha256=DIGEST, fast_us=FAST, slow_us=SLOW,
                  raw_streams={str(d): len(group) for d, group in sorted(seen.items())},
                  by_silence_ms=strata,
                  identical_ids={str(d): panel([group[k] for k in sorted(common)])
                                 for d, group in sorted(kept.items())},
                  primary_language={key: panel([z for z in kept[500].values() if z[0] == key])
                                    for key in sorted({z[0] for z in kept[500].values()})})
    ref = json.loads((Path(__file__).resolve().parents[1] / "streaming" /
                      "results.json").read_text(encoding="utf-8"))["all"]["policies"]
    for p in ("deadline", "matching", "offline"):
        for k in ("early", "late", "violations", "erasures", "rewrite_events"):
            assert ref[p][k] == strata["500"]["policies"][p][k]
    if args.check:
        assert result == json.loads(RESULT.read_text(encoding="utf-8"))
        print("verified", RESULT.name)
    else:
        RESULT.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(strata["500"], indent=2))
    for panel_name in ("by_silence_ms", "identical_ids", "primary_language"):
        for key, stats in result[panel_name].items():
            print(panel_name, key, stats["streams"],
                  {p: z["violations"] for p, z in stats["policies"].items()})


if __name__ == "__main__":
    main()
