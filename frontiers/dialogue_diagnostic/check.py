"""Offline, post-hoc diagnostics of the geometry of the annotated span IDs."""
from collections import Counter, defaultdict
from hashlib import sha256
import argparse
import json
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parent
DATA = BASE.parent / "dialogue_history"
sys.dont_write_bytecode = True
sys.path.insert(0, str(DATA))
from source import load, MEMBERS

WINDOWS = {"direct": (0, 0), "before1": (1, 0), "after1": (0, 1),
           "both1": (1, 1), "both2": (2, 2)}


def require(test):
    if not test:
        raise ValueError("unexpected data structure or inconsistent counts")


def positions(documents):
    loc, sizes = {}, {}
    for domain, docs in documents["doc_data"].items():
        for doc_id, doc in docs.items():
            spans = doc["spans"]
            require(doc_id == doc["doc_id"] and domain == doc["domain"])
            ordered = sorted(spans, key=lambda j: (int(spans[j]["start_sp"]),
                                                   int(spans[j]["end_sp"]), str(j)))
            sizes[domain, doc_id] = len(ordered)
            for i, j in enumerate(ordered):
                require(j == spans[j]["id_sp"] and type(j) is str)
                loc[domain, doc_id, j] = ((domain, doc_id), i)
    return loc, sizes


def measure(ref, target, sizes):
    # Each source independently contributes an interval in its own document.
    # Compare with a direct test of offsets for every required target span.
    counts = {"same_document": int(bool({d for d, _ in ref} & {d for d, _ in target}))}
    for name, (before, after) in WINDOWS.items():
        expanded = {(doc, j) for doc, i in ref
                    for j in range(max(0, i-before), min(sizes[doc], i+after+1))}
        ok = target <= expanded
        require(ok == all(any(a == b and -before <= j-i <= after for a, i in ref)
                          for b, j in target))
        counts[name] = int(ok)
        counts[name + "_above10"] = int(len(expanded) > 10)
    require(counts["direct"] <= min(counts["before1"], counts["after1"]))
    require(max(counts["before1"], counts["after1"]) <= counts["both1"]
            <= counts["both2"] <= counts["same_document"])
    return counts


def analyze():
    dialogue, documents = load(offline=True)
    loc, sizes = positions(documents)
    stats = Counter(agent_without_references=0)
    coverage = defaultdict(lambda: defaultdict(Counter))
    seen, ids = set(), set()
    for domain, dialogs in dialogue["dial_data"].items():
        for dialog in dialogs:
            key = dialog["dial_id"]
            require(key not in ids)
            ids.add(key)
            prior = None
            previous_role, previous_refs = None, None
            seen_agent = False
            for idx, turn in enumerate(dialog["turns"], 1):
                require(turn["turn_id"] == idx and turn["role"] in ("user", "agent"))
                refs = {loc[domain, r["doc_id"], r["id_sp"]] for r in turn["references"]}
                stats["turns"] += 1
                if turn["role"] == "agent":
                    stats["agent_turns"] += 1
                    if not refs:
                        stats["agent_without_references"] += 1
                    elif previous_role != "user":
                        stats["agent_not_after_user"] += 1
                    else:
                        require(previous_refs and (key, idx) not in seen)
                        seen.add((key, idx))
                        size = "single" if len(refs) == 1 else "multiple"
                        if not seen_agent:
                            strata = ["first", "first_" + size]
                            stats["first_agent_after_user"] += 1
                        else:
                            require(prior)
                            same = bool({d for d, _ in prior} & {d for d, _ in refs})
                            label = "same_agent_doc" if same else "different_agent_doc"
                            strata = ["main", size, label, label + "_" + size]
                            stats["main"] += 1
                            stats["main_targets_over10"] += int(len(refs) > 10)
                        anchors = {"immediate_user": previous_refs}
                        if prior:
                            anchors["previous_annotated_agent"] = prior
                        for role, anchor in anchors.items():
                            delta = measure(anchor, refs, sizes)
                            for s in strata:
                                coverage[s][role].update(delta)
                                coverage[s][role]["n"] += 1
                    if refs:
                        prior = refs
                    seen_agent = True
                previous_role, previous_refs = turn["role"], refs
    stats["dialogues"] = len(ids)
    require(stats["main"] == 3766)
    require(stats["main"] + stats["first_agent_after_user"] +
            stats["agent_not_after_user"] + stats["agent_without_references"] == stats["agent_turns"])
    for role in coverage["main"]:
        for total, a, b in [("main", "single", "multiple"),
                            ("main", "same_agent_doc", "different_agent_doc"),
                            ("same_agent_doc", "same_agent_doc_single", "same_agent_doc_multiple"),
                            ("different_agent_doc", "different_agent_doc_single", "different_agent_doc_multiple")]:
            require(coverage[total][role] == coverage[a][role] + coverage[b][role])
    user = "immediate_user"
    require(coverage["first"][user] == coverage["first_single"][user] + coverage["first_multiple"][user])
    return dict(counts=stats, windows=WINDOWS, gold_coverage=coverage,
                input_sha256={name: h for name, _, h in MEMBERS},
                eligibility_protocol_sha256=sha256((DATA / "PROTOCOL.md").read_bytes()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate only summary.json")
    args = parser.parse_args()
    summary = analyze()
    payload = (json.dumps(summary, indent=2, sort_keys=True) + "\n").encode()
    path = BASE / "summary.json"
    if args.write:
        path.write_bytes(payload)
    require(payload == path.read_bytes())
    print("PASS", dict(summary["counts"]))
