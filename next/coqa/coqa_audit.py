"""Second implementation. Verify main effects and examine exact-lookup failures."""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import string

import numpy as np

from coqa import HERE, retrieve, sha
from audit import make_index, outputs, paired_ci

METHODS = ("BF","E10","Epm","E10_shift","Epm_shift",
           "E10_cap","Epm_cap","E10_shift_cap","Epm_shift_cap")
PAIRS = tuple((x,"BF") for x in METHODS[1:]) + (
    ("E10","Epm"), ("E10_shift","Epm_shift"),
    ("E10_cap","Epm_cap"), ("E10_shift_cap","Epm_shift_cap"))


def cleaned(text):
    text = text.strip().lower()
    plain = "".join(c for c in text if c not in string.punctuation)
    result = re.sub(r"\b(?:a|an|the)\b"," ",plain)
    return " ".join(result.split()) or text


def search(docs, previous):
    if cleaned(previous) in ("","unknown"):
        return None
    found = None
    for d,story in enumerate(docs):
        k = story.find(previous)
        if k == -1:
            continue
        if found is not None or k != story.rfind(previous):
            return None
        found = (d, k+len(previous)-len(previous.lstrip()), k+len(previous.rstrip()))
    return found


def rolling_rank(score, dialog, docs, registry, locators, positions, costs):
    history = []
    previous = ""
    for question,answer in zip(dialog["questions"],dialog["answers"], strict=True):
        now = score(question["input_text"])
        if history:
            # Direct closed-form sum by distance (including natural answers).
            b = now.copy()
            q = now.copy()
            for age, term in enumerate(history[::-1], start=1):
                b += term / 2**age
                if age%2 == 0:
                    q += term / 2**age
            basis = [outputs(positions, costs, scores) for scores in (now,b,q,history[-1])]
            if previous not in registry:
                registry[previous] = search(docs,previous)
            match = registry[previous]
            baseline = basis[1][1]
            if match is None:
                selections = [baseline]*len(METHODS)
            else:
                d, k, _ = match
                first_id = int(locators[docs[d]][k])
                assert first_id >= 0
                seq, i = positions[first_id]
                windows = []
                for moved in (False,True):
                    for offset in (0,-4):
                        left = i+offset
                        if moved:
                            left = max(0, min(len(seq)-10, left))
                        selected = [sid for j,sid in enumerate(seq) if left <= j < left+10]
                        assert first_id in selected
                        windows.append(selected)
                budget = sum(costs[sid] for sid in baseline)
                trimmed = []
                for window in windows:
                    accepted = []
                    for sid in window:
                        if sum(costs[j] for j in accepted)+costs[sid] <= budget:
                            accepted.append(sid)
                    assert sum(costs[j] for j in accepted) <= budget
                    trimmed.append(accepted)
                selections = [baseline]+windows+trimmed
            yield basis, selections, match, cleaned(previous) in {"yes","no","unknown"}
        previous = answer["input_text"]
        history += [now,score(previous)]


def independent_judge(doc, question, answer, refs, ids):
    def locate(item):
        assert item["turn_id"] == question["turn_id"]
        if cleaned(item["input_text"]) in {"unknown",""}:
            return None
        i,j = item["span_start"],item["span_end"]
        assert 0<=i<j<=len(doc) and doc[i:j]==item["span_text"]
        sent = set(ids[i:j]) - {-1}
        assert sent
        return sent
    group = locate(answer)
    if group is None:
        return None, False
    raw = answer["span_text"].strip()
    valid = (doc.find(raw)==doc.rfind(raw) and len(refs) == 3
             and all(cleaned(item["input_text"])==cleaned(answer["input_text"])
                     and locate(item)==group for item in refs))
    return group,valid


def assemble(data, protect):
    docs = sorted({d["story"] for d in data})
    positions, locators, costs, score = make_index([("","",s) for s in docs], protect)
    registry = {}
    rows = []
    for d, dialog in enumerate(data):
        evidence = list(rolling_rank(score,dialog,docs,registry,locators,positions,costs))
        text = dialog["story"]
        for t,(basis,selections,match,short) in enumerate(evidence,1):
            gold, strict = independent_judge(text, dialog["questions"][t], dialog["answers"][t],
                                             [a[t] for a in dialog["additional_answers"].values()],
                                             locators[text])
            if gold is None:
                continue
            state = "no_match"
            if match:
                owner,i,j = match
                if docs[owner] != text:
                    state = "wrong_story"
                else:
                    prev = dialog["answers"][t-1]
                    state = ("inside_previous_rationale" if prev["span_start"] <= i < j <= prev["span_end"]
                             else "same_story_outside_previous_rationale")
            original = [int(gold.issubset(o)) for group in basis for o in group]
            hits = [int(gold.issubset(o)) for o in selections]
            words = [sum(costs[k] for k in o) for o in selections]
            rows.append((d,strict,state,short,original,hits,words))
    return rows


def summarize(rows, target):
    n = len(rows)
    assert n == target["n"]
    dialogs,_,state,short,original,hits,words = zip(*rows,strict=True)
    original = np.array(original,dtype=np.int16)
    hits = np.array(hits,dtype=np.int16)
    words = np.array(words)
    assert (words[:,5:] <= words[:,[0]]).all()
    for i,c in enumerate(("A","B","Q","R")):
        for j,w in enumerate(("W","F","F_cap_W")):
            assert int(original[:,i*3+j].sum()) == target["metrics"][f"{c}.{w}"]["complete"]
    for j,m in ((1,"E10"),(2,"Epm")):
        assert int(hits[:,j].sum()) == target["metrics"][m]["complete"]
        assert round(float(words[:,j].mean()),6) == target["metrics"][m]["mean_body_words"]
    all_masks = {"all":np.ones(n,dtype=bool), "previous_yes_no_unknown":np.array(short),
                 "previous_other":~np.array(short)}
    loc = {}
    for key,mask in all_masks.items():
        tally = Counter(s for s,keep in zip(state,mask) if keep)
        unique = int(mask.sum())-tally["no_match"]
        correct = unique-tally["wrong_story"]
        loc[key] = {"n":int(mask.sum()), "unique":unique, "true_story":correct,
                    "inside_previous_rationale":tally["inside_previous_rationale"],
                    "wrong_story":tally["wrong_story"],
                    "precision_pct":round(100*correct/unique,6) if unique else None}
    assert loc["all"]["unique"] == target["exact_previous_answer_status"]["unique"]
    metrics = {m:{"complete":int(hits[:,i].sum()), "complete_pct":round(100*float(hits[:,i].mean()),6),
                  "mean_words":round(float(words[:,i].mean()),6)}
               for i,m in enumerate(METHODS)}
    contrasts = {"B.F_vs_B.W":original[:,4]-original[:,3],
                 "B.F_cap_W_vs_B.W":original[:,5]-original[:,3]}
    for left,right in PAIRS:
        contrasts[left+"_vs_"+right] = hits[:,METHODS.index(left)]-hits[:,METHODS.index(right)]
    intervals = paired_ci(dialogs,np.column_stack(list(contrasts.values())))
    comparisons = {}
    for i,(name,delta) in enumerate(contrasts.items()):
        wins, losses = int((delta>0).sum()), int((delta<0).sum())
        net = int(delta.sum())
        assert wins-losses==net
        comparisons[name] = {"net":net,"win":wins, "loss":losses, "difference_pp":round(net*100/n,6),
                             "ci95_pp":intervals[i].tolist()}
        if i<2:
            ref = target["contrasts"][name]
            assert wins == ref["win_turns"] and losses == ref["loss_turns"]
            assert comparisons[name]["ci95_pp"] == ref["ci95_pp"]
    return {"n":n,"localization":loc,"metrics":metrics,"contrasts":comparisons}


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    data = retrieve(offline=True)
    reference = json.loads((HERE/"results.json").read_text(encoding="utf-8"))
    output = {"check":"Independent main-effect reconstruction and exploratory exact match diagnostics",
              "main_results_sha256_lf":sha(HERE/"results.json"),
              "audit_sha256_lf":sha(Path(__file__)),
              "dependencies_sha256_lf":sha(HERE.parent/"quac"/"audit.py")}
    for name,protect in (("punctuation",False), ("protected",True)):
        records = assemble(data,protect)
        target = reference[name]["subsets"]
        output[name] = {"strict": summarize([r for r in records if r[1]],target["strict"]),
                        "broad": summarize(records,target["broad"])}
        print(name,"independent reconstruction passed", output[name]["strict"]["localization"], flush=True)
    path = HERE/"audit.json"
    encoded = json.dumps(output,ensure_ascii=False,indent=2)+"\n"
    if args.check:
        assert encoded == path.read_text(encoding="utf-8")
        print("All audit results match.")
    else:
        path.write_text(encoded,encoding="utf-8",newline="\n")


if __name__ == "__main__":
    main()
