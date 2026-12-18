"""Replay a pinned public event log, without retaining text, audio or IDs."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
import math
from pathlib import Path
import re
from urllib.request import urlopen

from display import FAST, SLOW, ONLINE, Display, replay, audit, conflicts, minimum_cover

COMMIT = "a885d2026a930620e4671d460f1eb854f5a722c0"
URL = ("https://raw.githubusercontent.com/unspecifiedcoder/streaming-asr-research/"
       + COMMIT + "/experiments/out/sarvam-streaming/raw-events.jsonl")
DIGEST = "87a6776d208376be86ac40142bb93914816d5ae1212fc02e90b5a4122a7cb757"
RESULT = Path(__file__).with_name("results.json")


def load_events(path=None):
    if path is None:
        with urlopen(URL, timeout=45) as response:
            data = response.read(6_000_000)
    else:
        data = path.read_bytes()
    if sha256(data).hexdigest() != DIGEST:
        raise ValueError("unexpected raw log SHA-256")
    rows = [json.loads(line) for line in data.splitlines() if line.strip()]
    chosen = [r for r in rows if r["silence_duration_ms"] == 500]
    assert len(chosen) == len({r["utterance_id"] for r in chosen}) == 205
    counts = Counter(raw_rows=len(rows), chosen=len(chosen))
    streams = []
    for r in chosen:
        assert r["source"] == "fleurs-human" and r["mode"] == "transcribe"
        assert r["params"]["model"] == "saaras:v3-realtime"
        assert r["params"]["stream_type"] == "balanced" and not r["errors"]
        ev = [e for e in r["events"] if e["event"] in (
            "transcript.partial", "transcript.final")]
        if sum(e["event"] == "transcript.final" for e in ev) > 1:
            counts["multiple_finals_excluded"] += 1
            continue
        assert len(ev) >= 2 and ev[-1]["event"] == "transcript.final"
        assert len({e["utterance_idx"] for e in ev}) == 1
        trace = tuple((round(e["t_ms"] * 1000), tuple(e["text"].split()),
                       e["event"] == "transcript.final") for e in ev)
        assert all(a[0] < b[0] for a, b in zip(trace, trace[1:]))
        counts["included"] += 1
        counts["partials"] += len(ev) - 1
        for key, subset in [("partial", ev[:-1]), ("final", ev[-1:])]:
            counts[key + "_streams_digit"] += any(re.search(r"\d", e["text"]) for e in subset)
            counts[key + "_tokens_digit"] += sum(bool(re.search(r"\d", w))
                for e in subset for w in e["text"].split())
            counts[key + "_streams_currency_symbol"] += any(
                re.search(r"[$€¥₹£]", e["text"]) for e in subset)
        streams.append((r["lang_tag"], trace))
    return counts, streams


def run_one(trace):
    raw = replay(trace, Display("immediate"))
    graph = conflicts(raw)
    misses, cost = minimum_cover(graph)
    score = {}
    for p in (*ONLINE, "offline"):
        controller = Display(p, offline_misses=misses if p == "offline" else None)
        score[p] = audit(replay(trace, controller))
        assert score[p]["hard"] == 0
        if p == "matching":
            pairs = controller.matching
            assert len(pairs) == len({a for a, b in pairs}) == len({b for a, b in pairs})
            assert all((("early", a), b) in graph.edges for a, b in pairs)
            assert score[p]["violations"] <= 2 * len(pairs)
    opt = score["offline"]
    assert cost == opt["violations"] * (graph.revoked + 1) + opt["erasures"]
    assert len(pairs) <= opt["violations"]
    assert all((s["violations"], s["erasures"]) >= (opt["violations"], opt["erasures"])
               for s in score.values())
    assert score["guard"]["early"] == score["deadline"]["late"] == 0
    assert score["immediate"]["erasures"] == graph.revoked
    assert score["uniform_slow"]["erasures"] == graph.forced_erasures
    live = {w.uid: w for f in raw if not f.final for w in f.live}
    early_edges = [(a, b) for (kind, a), b in graph.edges if kind == "early"]
    c = Counter(streams=1, new_prefixes=len(live),
                changed=sum(w.changed for w in live.values()),
                final_words=len(raw[-1].live),
                final_only=sum(w.birth == raw[-1].t for w in raw[-1].live),
                ordinary_due=opt["ordinary_due"],
                violation_edges=len(early_edges), conflict_streams=bool(early_edges),
                unavoidable_erasures=graph.forced_erasures, matched=len(pairs))
    assert score["deadline"]["early"] == len({a for a, b in early_edges})
    assert score["guard"]["late"] == len({b for a, b in early_edges})
    return c, score


def summarize(cases):
    counts = sum((c for c, _ in cases), Counter())
    policies = {}
    for p in (*ONLINE, "offline"):
        rows = [s[p] for _, s in cases]
        delays = sorted(d for r in rows for d in r["delays"])
        values = {k: sum(r[k] for r in rows) for k in (
            "early", "late", "violations", "hard", "erasures", "final_erasures",
            "rewrite_events")}
        values["revoked_word_seconds"] = round(sum(r["erased_us"] for r in rows) / 1e6, 3)
        values["mean_final_delay_ms"] = round(sum(delays) / (1000 * len(delays)), 3)
        values["p95_final_delay_ms"] = delays[math.ceil(0.95 * len(delays)) - 1] / 1000
        values["above_minimum_violation_streams"] = sum(
            s[p]["violations"] > s["offline"]["violations"] for _, s in cases)
        policies[p] = values
    paired = {}
    for alt in ("guard", "deadline", "offline"):
        diff = [s["matching"]["violations"] - s[alt]["violations"] for _, s in cases]
        paired["matching_vs_" + alt] = dict(fewer=sum(d < 0 for d in diff),
            tied=diff.count(0), more=sum(d > 0 for d in diff), total_delta=sum(diff))
    return dict(episodes=dict(counts), policies=policies, paired_streams=paired)


def main():
    parser = ArgumentParser()
    parser.add_argument("--input", type=Path, help="optional exact upstream log file")
    parser.add_argument("--check", action="store_true", help="verify existing aggregate")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("run without -O to keep verification active")
    meta, streams = load_events(args.input)
    cases = [(lang, run_one(trace)) for lang, trace in streams]
    result = dict(url=URL, sha256=DIGEST, filter_counts=dict(meta),
                  fast_ms=FAST // 1000, slow_ms=SLOW // 1000,
                  all=summarize([case for _, case in cases]))
    for key in sorted({lang for lang, _ in cases}):
        result[key] = summarize([case for lang, case in cases if lang == key])
    if args.check:
        assert json.loads(RESULT.read_text(encoding="utf-8")) == result, "aggregate mismatch"
        print("verified", RESULT.name)
    else:
        RESULT.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n",
                          encoding="utf-8")
    print(json.dumps({"filter_counts": result["filter_counts"], "all": result["all"]},
                     indent=2))


if __name__ == "__main__":
    main()
