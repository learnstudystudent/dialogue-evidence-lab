"""Exercise the live text API and compare it with stored offline predictions."""
import argparse
import json
from pathlib import Path
import numpy as np

from search import Retriever


def verify_witness(row):
    w = row["witness"]
    n = len(w["ordered_pool"])
    a,b = [0]*n,[0]*n
    x,y = set(w["selected_rows"]),set(w["rival_rows"])
    sx = sy = 0
    for l,r,m in w["intervals"]:
        assert 1<=l<=r<=n and r-l<=2 and m>0
        assert not set(range(l,r)).intersection(w["break_after"])
        a[l-1] += m
        b[r-1] += m
        if set(range(l,r+1))<=x:
            sx += m
        if set(range(l,r+1))<=y:
            sy += m
    assert a==w["start"] and b==w["end"]
    assert sx==w["selected_score"] and sy==w["rival_score"]
    assert sy-sx==row["score_units"]["worst_regret"]
    for mask in (x,y):
        assert len(mask)<=row["max_items"] and sum(w["cost"][i-1] for i in mask)<=row["max_words"]
    assert row["words"]==sum(w["cost"][i-1] for i in x)


def test(mode,device):
    ex = json.loads(Path(__file__).with_name("example.json").read_text(encoding="utf8"))
    engine = Retriever(ex["documents"],mode,device)
    history = ex["history"]
    frozen = engine.prepare(history)
    # The full online path and the stream emitting at all user turns must agree.
    stream = engine.context(engine.idx)
    if engine.encoder is not None:
        vecs = engine.encoder.encode([t["text"] for t in history],kind="query").astype(np.float64)
        mem = np.zeros(vecs.shape[1])
    for i,t in enumerate(history):
        if engine.encoder is not None:
            mem = .5*mem+vecs[i]
            if t["role"]=="user":
                ea,eb = np.stack((vecs[i],mem)) @ engine.embeddings.T
                stream.supply_semantic_queries(ea,eb)
        out = stream.add(t["role"]=="user",t["text"])
    if engine.encoder is not None:
        out = out[1]
    for name in ("ids","run","rows"):
        assert np.array_equal(out[name],frozen[name])
    assert np.allclose(out["x"],frozen["x"],rtol=1e-6,atol=2e-7)
    calls = 0
    for rule in ("joint","item","robust","maximin"):
        for k,b in [(0,0),(4,56),(1,3),(10,None),(3,1000)]:
            res = engine.choose(frozen,mode=rule,max_items=k,max_words=b,show_witness=True)
            verify_witness(res)
            calls += 1
            if rule=="joint" and k==4:
                assert {3,4}<={item["section_position"] for item in res["selected"] if item["document"]=="library"}
    print("PASS",mode,calls,"decisions and witnesses")


if __name__=="__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--model",choices=("lexical","fusion","both"),default="both")
    p.add_argument("--device",choices=("auto","cuda","cpu"),default="auto")
    args = p.parse_args()
    for m in ("lexical","fusion"):
        if args.model in (m,"both"):
            test(m,args.device)
