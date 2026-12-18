"""Inspect the support of the legacy SMCalFlow probe, not a new classifier.

This check uses only the user's local dataset copies. No examples are exported.
"""
import argparse
from collections import Counter
import json
import re

from validation.smcalflow import dataset, extract_label, records
from phase3.score import OUT, check


def run():
    train, _ = records("train", False)
    seen = {text for text,_ in train}
    count = Counter()
    selections = {key:Counter() for key in ("eligible","scored","scored_revision","scored_later_revision")}
    op = re.compile(r"\(ReviseConstraint(?=[\s)])")
    for dialog in dataset("valid"):
        turns = [t for t in dialog["turns"] if not t["skip"]]
        count["all_turns"] += len(dialog["turns"])
        count["nonskip_turns"] += len(turns)
        ops = [bool(op.search(re.sub(r'"(?:[^"\\]|\\.)*"', '""', t["lispress"]))) for t in turns]
        count["revision_turns"] += sum(ops)
        for pos, turn in enumerate(turns):
            text = " ".join(turn["user_utterance"]["original_text"].casefold().split())
            label = extract_label(turn["lispress"])
            if label is None or not text:
                continue
            name = ("clock","relative")[label]
            selections["eligible"][name] += 1
            if text in seen:
                continue
            selections["scored"][name] += 1
            if ops[pos]:
                selections["scored_revision"][name] += 1
            # Co-occurrence is only an upper bound on revisiting the same event.
            if any(ops[pos+1:]):
                selections["scored_later_revision"][name] += 1
    ref = json.loads((OUT.parent/"smcalflow.json").read_bytes())
    check(sum(selections["scored"].values()) == ref["scored"])
    check(selections["scored"]["relative"] == ref["positives"])
    return dict(counts=dict(count), slices=selections,
                description="ReviseConstraint operator, excluding string literals. A later occurrence can be unrelated.")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    obj=run()
    path=OUT/"coverage.json"
    raw=(json.dumps(obj,indent=2,sort_keys=True)+"\n").encode()
    if args.write:
        path.write_bytes(raw)
    check(path.read_bytes()==raw)
    print("PASS",obj)
