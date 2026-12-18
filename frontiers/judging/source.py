"""Join archived public MT-Bench releases in RAM. No raw files or text exported."""
from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass
from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
import json
import re
import time

import pyarrow.parquet as pq
import requests

HF = "https://huggingface.co/"
DATA = HF + "datasets/lmsys/mt_bench_human_judgments/resolve/f7d2896d2cc5d80f8b55c2bbc722613555233c25/data/"
SPACE = HF + "spaces/lmsys/mt-bench/resolve/85425b615f50a27c4f9d235a6a566748c7f0e700/data/mt_bench/model_judgment/"
FILES = {
    "human": (DATA + "human-00000-of-00001-25f4910818759289.parquet",
              "4877bc46a40929f4082c3c79593700fb897b1d6c7f4c473032694a01322f5769"),
    "public_fused": (DATA + "gpt4_pair-00000-of-00001-c0b431264a82ddc0.parquet",
                     "57068327ffb5f8fddb15fedbbfe40b26fe862da2326331e5cf64a42320a00e71"),
    "both_orders": (SPACE + "gpt-4_pair.jsonl",
                    "2b1a6aeda86040ea09987e650ec5cbd5c146d577dcb812e1001d92eecbe8aca5"),
}
TIE = 2
Key = tuple[int, int, str, str]


@dataclass(frozen=True)
class Comparison:
    key: Key
    # First show the lexicographically first model on the left, then on the right.
    verdicts: tuple[int, int]
    votes: tuple[int, int, int]
    char_lengths: tuple[int, int]
    unique_votes: tuple[int, int, int]


def get_file(name: str) -> bytes:
    url, digest = FILES[name]
    for attempt in range(3):
        try:
            r = requests.get(url, timeout=(12, 90))
            r.raise_for_status()
            break
        except requests.RequestException:
            if attempt == 2:
                raise
            time.sleep(2 ** attempt)
    if hashlib.sha256(r.content).hexdigest() != digest:
        raise ValueError(f"Unexpected SHA-256 for {name}")
    return r.content


def key(row, a, b):
    return row["question_id"], row["turn"], *sorted((a, b))


def content(row):
    return {row[f"model_{side}"]: tuple(m["content"] for m in row[f"conversation_{side}"])
            for side in ("a", "b")}


def label(row, which):
    if which in {"tie", "tie (inconsistent)"}:
        return which
    return row[which]


def matches_prompt(prompt, turn, a, b):
    """Require exact user/answer strings in their labeled slots, incl. turn 1 for turn 2."""
    if turn == 1:
        return (prompt.startswith("[User Question]\n" + a[0] + "\n\n")
                and prompt.endswith(
                    "[The Start of Assistant A's Answer]\n" + a[1] + "\n[The End of Assistant A's Answer]\n\n"
                    "[The Start of Assistant B's Answer]\n" + b[1] + "\n[The End of Assistant B's Answer]"))
    assert turn == 2
    def segment(slot, convo):
        return (f"<|The Start of Assistant {slot}'s Conversation with User|>\n\n"
                f"### User:\n{convo[0]}\n\n### Assistant {slot}:\n{convo[1]}\n\n"
                f"### User:\n{convo[2]}\n\n### Assistant {slot}:\n{convo[3]}\n\n"
                f"<|The End of Assistant {slot}'s Conversation with User|>")
    return prompt.endswith(segment("A", a) + "\n\n\n" + segment("B", b))


def verify_pair(row, conv):
    """Extract exactly one bracket marker per call, independent of the archived winner."""
    a, b = row["model_1"], row["model_2"]
    order = sorted((a, b))
    output = {}
    ok = True
    marker_count = 0
    for i, left, right in ((1, a, b), (2, b, a)):
        prompt = row[f"g{i}_user_prompt"]
        ok &= matches_prompt(prompt, row["turn"], conv[left], conv[right])
        markers = re.findall(r"\[\[([ABC])\]\]", row[f"g{i}_judgment"])
        if len(markers) != 1:
            continue
        parsed = {"A": left, "B": right, "C": "tie"}[markers[0]]
        if parsed != label(row, row[f"g{i}_winner"]):
            raise AssertionError("Winner field disagrees with slot identity")
        marker_count += 1
        output[left] = parsed
    if marker_count == 2:
        v = tuple(output[x] for x in order)
        return ok, marker_count, v
    return ok, marker_count, None


def load():
    with ThreadPoolExecutor(max_workers=3) as pool:
        files = dict(zip(FILES, pool.map(get_file, FILES)))
    human, fused = (pq.read_table(io.BytesIO(files[k])).to_pylist()
                    for k in ("human", "public_fused"))
    refs = {}
    for r in fused:
        k = key(r, r["model_a"], r["model_b"])
        assert k not in refs
        refs[k] = r
    human_votes = defaultdict(Counter)
    people = {}
    unique = defaultdict(Counter)
    prompts = {}
    questions = {}
    audit = Counter()
    for r in human:
        k = key(r, r["model_a"], r["model_b"])
        assert content(r) == content(refs[k])
        text = " ".join(content(r)[k[2]][0].casefold().split())
        assert questions.setdefault(k[0], text) == text
        assert prompts.setdefault(text, k[0]) == k[0]
        y = label(r, r["winner"])
        human_votes[k][y] += 1
        if (k, r["judge"]) not in people:
            unique[k][y] += 1
        assert people.setdefault((k, r["judge"]), y) == y
    assert len(refs) == 2400 and len(human) == 3355
    audit["human_votes"] = len(human)
    audit["human_keys"] = len(human_votes)
    audit["distinct_normalized_first_prompts"] = len(prompts)
    audit["repeat_votes_same_person_key"] = len(human) - len(people)
    audit["public_fused_keys"] = len(refs)
    raw = defaultdict(list)
    for line in io.BytesIO(files["both_orders"]):
        row = json.loads(line)
        k = key(row, row["model_1"], row["model_2"])
        if k in refs:
            assert row["judge"][0] == "gpt-4"
            raw[k].append(row)
    assert set(raw) == set(refs)
    result = {"earliest": [], "later": [], "same_prompt_keys": set()}
    for k in sorted(raw):
        candidates = sorted(raw[k], key=lambda r: r["tstamp"])
        assert len(candidates) in (1, 2)
        assert len({r["tstamp"] for r in candidates}) == len(candidates)
        conv = content(refs[k])
        a, b = k[2:]
        assert conv[a][::2] == conv[b][::2]
        old_signature = None
        for j, row in enumerate(candidates):
            version = ("earliest", "later")[j]
            pre = version + "_"
            audit[pre+"keys"] += 1
            ok, valid, v = verify_pair(row, conv)
            audit[pre+"valid_markers"] += valid
            audit[pre+"missing_or_ambiguous_markers"] += 2-valid
            audit[pre+"text_mismatches"] += int(not ok)
            audit[pre+"invalid_pairs"] += int(v is None)
            if v is not None:
                merged = v[0] if v[0] == v[1] else "tie (inconsistent)"
                audit[pre+"fused_differences"] += int(merged != label(refs[k], refs[k]["winner"]))
            if k not in human_votes:
                continue
            audit[pre+"has_human"] += 1
            if not ok or v is None:
                audit[pre+"excluded_with_human"] += 1
                audit[pre+"excluded_votes"] += sum(human_votes[k].values())
                continue
            signature = (row["judge"], sorted([(row["model_1"], row["g1_user_prompt"]),
                                               (row["model_2"], row["g2_user_prompt"])]))
            if j == 0:
                old_signature = signature
            elif old_signature is not None:
                audit["repeat_prompt_or_judge_name_differs"] += int(signature != old_signature)
                if signature == old_signature:
                    result["same_prompt_keys"].add(k)
            y = tuple(human_votes[k][x] for x in (a, b, "tie"))
            lengths = tuple(len(conv[x][k[1]*2-1]) for x in (a, b))
            uy = tuple(unique[k][x] for x in (a, b, "tie"))
            result[version].append(Comparison(k, tuple((a, b, "tie").index(x) for x in v), y, lengths, uy))
            audit[pre+"retained_keys"] += 1
            audit[pre+"retained_votes"] += sum(y)
    return dict(audit), result


if __name__ == "__main__":
    a, rows = load()
    print(json.dumps(a, ensure_ascii=False, indent=2, sort_keys=True))

