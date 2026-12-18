"""Generate a stand-alone local research inspection page from saved results."""
from pathlib import Path
import argparse
import json
import re

HERE=Path(__file__).resolve().parent


def load(path):
    return json.loads((HERE/path).read_bytes())


def data():
    r=load("comparison/results.json")
    e=load("evidence/summary.json")
    t=load("transfer/summary.json")
    q=load("judging/results.json")["primary"]
    s=load("stream_check/summary.json")
    raw=load("streaming/results.json")
    h=e["sentence"]["threshold_by_budget"]["5"]
    assert r["n"]==6666 and h["nonadditive_swap"]==217
    triples=[["FEVER",h["nested"]+h["nonadditive_swap"],h["nonadditive_swap"],
             h["swap_also_singleton"],h["always_false"]]]
    for k,name in [("feverous","FEVEROUS"),("scifact","SciFact")]:
        x=t[k]["five"]
        c=x["cohorts"]["reachable"]
        assert c["undetermined"]==0
        triples.append([name,c["nonempty"],c["nonadditive"],c["nonadditive_has_singleton"],
                       x["always_false"]])
    pairs={}
    for k,results in r["difference_counts"].items():
        pairs[k]={}
        for key,d in results.items():
            a,b=key.split("-")
            full=r["count_metrics"][k]
            assert full[a]["complete"]-full[b]["complete"]==d["complete_difference"]
            pairs[k][key]={"gap":d["complete_difference"],
                           "a":full[a]["complete"],"b":full[b]["complete"],
                           "r":[[d[m+"_low"],d[m+"_high"],d[m+"_variable"]]
                                for m in ("binary","shortest","margins")]}
    assert all(v["r"][0][0]>0 for row in pairs.values() for v in row.values())
    strata=q["strata"]
    mismatch=[]
    for keys in (("same_win","double_tie"),("mixed","opposed")):
        n=sum(strata[k]["n"] for k in keys)
        misses=sum(strata[k]["n"]*(1-strata[k]["accuracy"]["one_random"]) for k in keys)
        mismatch.append([n,misses/n,misses])
    assert abs(mismatch[0][2]/sum(v[2] for v in mismatch)-q["stable_share_of_single_mismatch"])<1e-9
    models={k:[q["strategies"][k][key] for key in ("extra_calls","per_key","per_vote")]
            for k in ("one_random","ties_only","random_cancel","predict_gain","all_conservative")}
    assert q["comparisons"]==1803 and q["votes"]==3337
    assert raw["filter_counts"]["included"]==201
    streaming={"all":s["by_silence_ms"]["500"]["policies"]}
    streaming.update({key:j["policies"] for key,j in s["primary_language"].items()})
    marker=load("comparison/marker_results.json")["multi_page_rows"]
    marker.update(load("comparison/principal_results.json")["multi_page_rows"])
    chunks=load("comparison/validity.json")["fever_test"]["rows"]
    storage=load("comparison/storage.json")
    assert storage["sizes"]["hybrid"]["file_bytes"]==464
    panels={"multi":{},"n3plus":{}}
    for tag in pairs["10"]:
        panels["multi"][tag]={m:[r[:4] for r in values[tag]] for m,values in marker.items()}
        panels["n3plus"][tag]=chunks["n3plus"][tag]
    for panel in panels.values():
        for models_pair in panel.values():
            for k,raw_value in enumerate(models_pair["principal"]):
                expected=raw_value[2]
                for series in models_pair.values():
                    lo,hi,d,u=series[k]
                    assert lo<=d<=hi and d==expected and u>=0
    dialogue={}
    review=load("history_review/direction.json")
    matched=load("history_review/matched.json")
    first=load("dialogue_history/controls.json")["panels"]
    second=load("dialogue_history/recheck.json")["cohorts"]
    for name,v in matched.items():
        dialogue[name]={}
        for band,c in v["groups"].items():
            devkey="multi_2_to_10" if band=="multi" else band
            if name=="validation":
                u=first[devkey]
                assert [c["n"],c["F"],c["W"]]==[u["n"],u["full"]["forward"],u["full"]["B_window"]]
            else:
                u=second["multiple" if band=="multi" else band]
                assert [c["n"],c["F"],c["W"]]==[u["n"],u["methods"]["F"]["full"],u["methods"]["W"]["full"]]
            assert c["limited_F"]-c["W"]==c["delta"]==c["gain"]-c["loss"]
            assert c["limited_words"]<=c["W_words"]
            dialogue[name][band]=[c[k] for k in ("n","W","F","limited_F","W_words","F_words","limited_words","gain","loss")]
        row=review[name]["main"]
        assert row["turns"]==dialogue[name]["all"][0]
        assert [row["ten_spans"][m] for m in ("W","F")]==dialogue[name]["all"][1:3]
    return dict(dialogue=dialogue,pairs=pairs,corpora=triples,mismatch=mismatch,judges=models,
                streaming=streaming,panels=panels)


def render():
    tpl=(HERE/"overview.template.html").read_text("utf8")
    for path in re.findall(r'href="([^"]+)"',tpl):
        assert (HERE/path).is_file(),path
    assert tpl.count("__DATA__")==1
    return tpl.replace("__DATA__",json.dumps(data(),separators=(",",":"),ensure_ascii=False,
                    allow_nan=False).replace("<",r"\u003c")).encode()


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--write",action="store_true")
    opts=cli.parse_args()
    path=HERE/"index.html"
    blob=render()
    if opts.write:
        path.write_bytes(blob)
    if path.read_bytes()!=blob:
        raise ValueError("overview changed")
    print("PASS overview",len(blob))
