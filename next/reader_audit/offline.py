"""Portable aggregate verification. Standard library, no datasets, weights or caches."""
from hashlib import sha256
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
READER = HERE.parent/"reader"


def digest(path):
    return sha256(path.read_bytes().replace(b"\r\n",b"\n")).hexdigest()


def run():
    if not __debug__:
        raise RuntimeError("Use assertions")
    main = json.loads((READER/"results.json").read_bytes())
    observed = json.loads((HERE/"audit.json").read_bytes())
    exact = json.loads((HERE/"logits.json").read_bytes())
    spans = json.loads((HERE/"spans.json").read_bytes())
    for script,h in spans["sources"].items():
        assert digest(HERE/script)==h
    root = digest(READER/"results.json")
    assert root==observed["reader_sha256"]==exact["source_sha256"]
    assert root=="ad43bd4e8ea76838ca8604a634816575204eee8d9d1877844051705e6f4ffbce"
    for script,h in observed["scripts"].items():
        assert digest(HERE/script)==h
    assert digest(HERE/"audit_logits.py")==exact["audit_sha256"]
    for tag in ("quac","coqa"):
        audit = observed["datasets"][tag]
        record = exact["datasets"][tag]
        a = main["answers"][tag]
        s = main["results"][tag]
        assert s["n"]==audit["positions"]["scored"]
        assert record["windows"]==audit["positions"]["windows"]==a["windows"]
        assert record["contexts"]==audit["positions"]["contexts"]==a["distinct_contexts"]
        assert record["questions"]==audit["positions"]["nonfirst"]==a["nonfirst"]
        assert record["returned"]==4*record["questions"]
        assert record["legal_spans"]==spans[tag]["legal_spans"]>0
        assert record["windows"]==spans[tag]["windows"]
        assert record["contexts"]==spans[tag]["contexts"]
        assert record["multi_window"]==spans[tag]["long_context"]
        assert record["legal_spans"]==spans[tag]["distinct_span_slots"]+spans[tag]["duplicated_by_overlap"]
        assert record["all_equal"] and audit["agrees_with_frozen_scores"]
        for k in ("window","span","replay","exhaustive"):
            assert record[k+"_disagreement"]==0
        if tag=="coqa":
            refs = audit["references"]
            assert refs["equivalent_additional_answers"]==3*s["n"]
            assert sum(refs[n] for n in ("invalid_primary","nonunique_rationale",
                        "answer_disagreement","rationale_disagreement"))+s["n"]==a["nonfirst"]
        for label,pair in s["paired"].items():
            newer,older = label.split(" minus ")
            for measure in ("F1","EM"):
                v = pair[measure]
                assert v["win"]+v["loss"]+v["tie"]==s["n"]
                upper = v["ci975"]
                lower = v["ci95"]
                assert upper[0]<=lower[0]<=lower[1]<=upper[1]
                gap = s["models"][newer][measure]-s["models"][older][measure]
                assert abs(v["delta"]-gap)<2e-6
            assert sum(v["n"] for v in pair["coverage"].values())==s["n"]
            contributions = sum(v["F1_contribution"] for v in pair["coverage"].values())
            assert abs(contributions-pair["F1"]["delta"])<3e-6
        assert s["confirm_lower_positive"]==(s["paired"]["X.D minus O.D"]["F1"]["ci975"][0]>0)
    print("PASS audit chain, span reconstruction, cohorts, paired results and coverage arithmetic")


if __name__=="__main__":
    run()
