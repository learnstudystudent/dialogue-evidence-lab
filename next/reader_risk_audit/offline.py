"""Verify aggregate integrity and arithmetic without local data or application imports."""
from hashlib import sha256
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
RISK = ROOT/"reader_risk"


def digest(path):
    return sha256(path.read_bytes().replace(b"\r\n",b"\n")).hexdigest()


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parent = json.loads((ROOT/"reader/results.json").read_bytes())
    report = json.loads((RISK/"results.json").read_bytes())
    tests = json.loads((HERE/"audit.json").read_bytes())
    games = json.loads((HERE/"bounds.json").read_bytes())
    seal = digest(RISK/"lock.json")
    for path,h in json.loads((RISK/"lock.json").read_bytes()).items():
        assert digest(ROOT/path)==h
    h = digest(RISK/"results.json")
    assert h==tests["result_sha256"]==games["result_sha256"]
    assert h=="80a20e577e849bac8dabfcf8e4c5c5d44cd0aba3c5b32552ff870f7dc54ef718"
    assert tests["audit_sha256"]==digest(HERE/"verify_risk.py")
    assert games["source_sha256"]==digest(HERE/"bounds.py")
    for tag in ("quac","coqa"):
        x,y = tests["datasets"][tag],games["datasets"][tag]
        a,m,s = x["actions"],report["metadata"][tag],report["results"][tag]
        prior = parent["results"][tag]
        assert m["lock"]==seal
        assert x["matched_statistics"] and s["n"]==x["n"]==prior["n"]
        assert s["dialogs"]==x["dialogs"]==prior["dialogs"]
        assert m["count"]==a["nonfirst"]==y["turns"]==parent["answers"][tag]["nonfirst"]
        assert y.get("zero_mass",0)==a["zero_mass"]
        assert y["checked_exact_bounds"]==y["turns"]-a["zero_mass"]
        assert y["checked_pure_regret"]==y["checked_joint_optimality"]==y["checked_exact_bounds"]
        assert a["choices"]==m["all_choices"]==a["new"]+a["reused_reader"]+a["reused_same_question"]
        assert a["choices"]==2*a["nonfirst"]+y["defender_masks"]
        assert a["new"]==m["new_contexts"]==x["unseen"]["contexts"]
        for k in ("windows","legal_spans"):
            assert x["unseen"][k]==m["new_span_checks"][k]
        assert sum(s["mixed_support"].values())==s["n"]
        assert 0<=s["strict_private_benefit"]<=s["risk_defined"]<=s["n"]
        for k in ("missed","imperfect_answer"):
            assert 0<=s["joint_zero"][k]<=s["joint_zero"]["n"]<=s["n"]
        joint = s["models"]["joint"]
        assert abs(joint["F1"]-prior["models"]["X.D"]["F1"])<1e-6
        assert joint["complete_hits"]==prior["models"]["X.D"]["hits"]
        assert s["models"]["private"]["regret_percent"]<=s["models"]["minimax"]["regret_percent"]<=joint["regret_percent"]
        for name,stats in s["paired"].items():
            newer,older = name.split(" minus ")
            for k,p in stats.items():
                key = {"words":"mean_words","hit_pp":"complete_hits"}.get(k,k)
                d = s["models"][newer][key]-s["models"][older][key]
                if k=="hit_pp":
                    d *= 100/s["n"]
                assert abs(d-p["delta"])<2e-7
                assert p["positive"]+p["negative"]+p["equal"]==s["n"]
                assert p["ci975"][0]<=p["ci95"][0]<=p["ci95"][1]<=p["ci975"][1]
        assert s["main_lower_positive"]==(s["paired"]["private minus minimax"]["F1"]["ci975"][0]>0)
    print("PASS risk seals, bounds, cache accounting, expected scores and paired statistics")


if __name__=="__main__":
    check()
