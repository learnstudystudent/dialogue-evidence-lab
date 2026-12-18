"""Check the released summaries against one another. Standard library, no network.

This fast comparison validates tables, protocol and source hashes; it is not a
substitute for recomputing the results or replaying the Lean kernel.
"""
from pathlib import Path
from hashlib import sha256
import json
import re
from build_overview import render

HERE=Path(__file__).resolve().parent


def get(name):
    return json.loads((HERE/(name+".json")).read_bytes())


def digest(name):
    return sha256((HERE/name).read_bytes()).hexdigest()


def dialogue():
    first=get("dialogue_history/summary")
    expansions=get("dialogue_history/windows")
    other=get("dialogue_history/recheck")
    directional=get("history_review/direction")
    initial=get("history_review/checks")["at10"]
    adjacent=get("history_review/neighbors")
    diag=get("dialogue_diagnostic/summary")
    strict=get("history_review/matched")
    for s,t in ((first,"PROTOCOL"),(expansions,"WINDOW_PROTOCOL"),(other,"RECHECK")):
        assert s["protocol_sha256"]==digest("dialogue_history/"+t+".md")
    assert diag["eligibility_protocol_sha256"]==first["protocol_sha256"]
    assert diag["counts"]["main"]==first["counts"]["eligible"]
    assert get("window_review/checks")["module_sha256"]==digest("dialogue_history/windows.py")
    tags={"main":"all","disjoint":"changed_doc","intersect":"repeat_doc",
          "no_previous_source":"no_previous","two_to_ten":"multi_2_to_10"}
    for key,t in tags.items():
        a=initial[key]
        v=first["cohorts"][t]
        assert v["n"]==a["turns"]
        for m in "ABH":
            r=v["at"]["10"][m]
            for k in ("any","all"):
                assert a[m+"_"+k]==r.get(k,0)
        for k,j in (("gain","over"),("loss","to")):
            assert a["B_"+k+"_"+j+"_A"]==v["at"]["10"]["B"].get(k+"_vs_A",0)
    for key,t in {**tags,"multi":"multi_2_to_10","single":"single"}.items():
        if key not in adjacent or t=="no_previous":
            continue
        x=expansions["cohorts"][t]
        assert adjacent[key]["turns"]==x["n"]
        for budget,prefix in (("ten_spans",""),("capped_by_B_words","capped_")):
            for m in "BWP":
                y=adjacent[key][budget][m]
                for k in ("full","any","words"):
                    assert x["methods"][m][prefix+k]==y["all" if k=="full" else k]
                if prefix:
                    assert x["methods"][m]["capped_n"]==y["spans"]
    control=get("dialogue_history/controls")["panels"]
    for split,block in directional.items():
        for key,t in (("main","all"),("disjoint","changed_doc"),("intersect","repeat_doc")):
            row=block[key]
            for m,name in zip("BWFL",("B","B_window","forward","backward")):
                if split=="validation":
                    assert row["ten_spans"][m]==control[t]["full"][name]
                else:
                    a=other["cohorts"][t]
                    assert row["turns"]==a["n"]
                    assert row["ten_spans"][m]==a["methods"][m]["full"]
                    assert row["capped_by_B_words"][m]==a["methods"][m]["capped_full"]
            if split=="train":
                d=other["cohorts"][t]["F_minus_W"]
                assert d["gain"]==row["ten_spans"]["F_gain_over_W"]
                assert d["loss"]==row["ten_spans"]["F_loss_to_W"]
        for field in strict[split]["groups"]["all"]:
            parts=strict[split]["groups"]
            assert parts["single"][field]+parts["multi"][field]==parts["all"][field]
    print("PASS dialogue: ordinary, expanded, budgeted, and label-only controls")


def evidence():
    assert get("review_rank/checks")["expected_file_sha256"]==digest("comparison/results.json")
    original=get("comparison/marker_results")
    independent=get("review_rank/marker_checks")
    assert independent["cohorts"]==original["cohorts"]
    for mark,sets in independent["multi_page_markers"].items():
        for pair,info in sets.items():
            v=original["summary"][mark][pair]
            assert [v["at10"][k] for k in ("difference_low","actual_difference","difference_high")]==info["at10_low_actual_high"]
            assert v["multi_zero_in_bounds"]==info["zero_in_bounds"]
    c=get("comparison/principal_results")["multi_page_rows"]["principal"]
    test=get("review_rank/principal_checks")["multi_page"]
    for pair,summary in test["pairs"].items():
        vals=c[pair]
        assert len(vals)==100
        assert min(r[0] for r in vals)==summary["min_lower"]
        assert [i for i,r in enumerate(vals,1) if r[0]==summary["min_lower"]]==summary["min_lower_k"]
        assert sum(r[0]>0 or r[1]<0 for r in vals)==summary["strict_winner_cutoffs"]
        assert vals[9][:4]==[summary["at10"][k] for k in ("low","high","observed","variable_pairs")]
    storage=get("comparison/storage")
    assert test["counts"]["zero_code"]==storage["principal_explicit"]["total"]
    assert test["counts"]["bits"]==storage["required_flag_bits"]
    assert test["counts"]["unique_minimum"]==storage["principal_single_minimal"]["total"]
    for folder,module,number in (("proof","Coupled",7),("role_proof","JointRole",6),
                                  ("principal_proof","ZeroMask",4)):
        s=(HERE/folder/"verified.txt").read_text("utf8")
        assert digest(folder+"/"+module+".lean") in s
        assert "replaying "+module in s and len(re.findall(r"depends on axioms:",s))==number
        assert "sorryAx" not in s
    print("PASS evidence: rankings, three code families, storage and three proof hashes")


def other():
    r=get("streaming/results")
    s=get("stream_check/summary")
    assert r["sha256"]==s["sha256"]
    x=s["by_silence_ms"]["500"]
    assert x["streams"]==r["all"]["episodes"]["streams"]
    for m in ("deadline","offline","matching"):
        for v in ("violations","early","late","erasures"):
            assert r["all"]["policies"][m][v]==x["policies"][m][v]
    j=get("judging/results")["primary"]
    assert sum(b["n"] for b in j["strata"].values())==j["comparisons"]
    assert j["strategies"]["predict_gain"]["extra_calls"]==j["strategies"]["random_cancel"]["extra_calls"]
    assert (HERE/"index.html").read_bytes()==render()
    print("PASS streaming, judging and regenerated offline dashboard")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Do not use -O")
    dialogue()
    evidence()
    other()
