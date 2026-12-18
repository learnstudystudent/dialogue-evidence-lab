"""Render a self-contained Chinese inspection page from the scored predictions."""
import argparse
import json
from pathlib import Path
from phase3.score import read, OUT, check

HERE = Path(__file__).resolve().parent


def build():
    x = read("inputs")
    cases = [json.loads(t) for t in (OUT/"mandarin_cases.jsonl").read_bytes().splitlines()]
    audit = json.loads((OUT/"direction.json").read_bytes())
    methods = audit["reuse_existing_candidate_k1"]
    hidden = {(h["model"],h["id"]):h for h in audit["hidden"]}
    pairs = {(m,r["id"]):r["policies"] for m,v in methods.items() for r in v["same_draft_cases"]}
    rows = []
    for c in cases:
        i = c["id"]
        row = dict(id=i, setup=x[i]["setup"], edit=c["instruction"], target=c["target"],
                   b=x[i]["values"], gold=c["gold"], answer=c["gold_answer"], models={})
        for m, r in c["runs"].items():
            h = hidden.get((m,i))
            check(bool(h) == r["hidden"])
            p = pairs.get((m,i))
            comp = type(r["draft"]) is dict and type(c["gold"]) is dict
            check(bool(p) == (m in methods and comp))
            kind = ("ok" if r["correct"] else "hidden" if h else "ask" if c["gold"]=="?" and
                    isinstance(r["draft"],dict) else "target" if comp else "other")
            row["models"][m] = dict(d=r["draft"], ans=r["answer"], kind=kind,
                             h=h["category"] if h else "", diff=h["numerical_diff_now_draft_gold"] if h else {},
                             witness=r["oracle_witness"]["assignments"] if r["oracle_witness"] else {},
                             fields={k:v["fields"] for k,v in p.items()} if p else {})
        rows.append(row)
    check(len(rows)==120)
    rows.sort(key=lambda z: (z["id"]!="668b40b5e35e",z["id"]))
    for m,v in audit["models"].items():
        check(sum(row["models"][m]["kind"]=="ok" for row in rows)==v["exact"])
        check(sum(row["models"][m]["kind"]=="ask" for row in rows)==v["disjoint_counts"]["should_ask"])
    data=dict(rows=rows,controls={m:dict(n=d["n"],measures=d["same_draft_controls"]) for m,d in methods.items()})
    tpl=(HERE/"audit.template.html").read_text("utf8")
    check(tpl.count("__DATA__")==1)
    return tpl.replace("__DATA__",json.dumps(data,ensure_ascii=False,separators=(",",":"),
                                    allow_nan=False).replace("<",r"\u003c")).encode()


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    p=HERE/"audit.html"
    buf=build()
    if ap.parse_args().write:
        p.write_bytes(buf)
    check(buf==p.read_bytes(),"inspection page changed")
    print("PASS 120 cases, six views, three matched controls",len(buf))
