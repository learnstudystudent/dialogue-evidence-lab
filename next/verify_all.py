"""Unified offline checks. No data downloads, no model cache access and no training."""
from __future__ import annotations
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent


def raw(name):
    return (ROOT/name).read_bytes().replace(b"\r\n",b"\n")


def obj(name):
    return json.loads(raw(name+".json"))


def check_lean():
    boundary = runpy.run_path(str(ROOT/"boundary_lean/verify.py"))
    six = runpy.run_path(str(ROOT/"six_lean/verify.py"))
    b_log = raw("boundary_lean/verified.txt").decode().splitlines()
    six_log = raw("six_lean/verified.txt").decode().splitlines()
    assert b_log[0]==six_log[0] and b_log[0].startswith("Lean (version 4.36.0")
    assert b_log[-1]=="PASS modules=9 unique_theorems=339 checked_definitions=2 axiom_reports=341"
    assert six_log[-1]=="PASS modules=5 unique_theorems=77 axiom_reports=77"
    assert sha256(raw("boundary_lean/verified.txt")).hexdigest()=="c93b6fef7fe1cc0344d5436e0bed1b570e1b7ab8ed8feddd3d6722014fa2b38e"
    assert sha256(raw("six_lean/verified.txt")).hexdigest()=="d1f888e986ebf5096d19fc5a274a429e4d5e4f954091a97fa08b1d7a39b9fded"
    names = set()
    for folder,module,count,digest in boundary["MODULES"]:
        body = raw(f"{folder}_lean/{module}.lean")
        assert sha256(body).hexdigest()==digest
        declarations,_ = boundary["declared"](module,body,count)
        assert not names & declarations
        names.update(declarations)
    six["snapshot"]("generate.py",six["GENERATOR"])
    new = set()
    for module,count,value in six["MODULES"]:
        new.update(six["expected"](six["snapshot"](module+".lean",value),count))
    six["audit"]("\n".join(x for x in six_log if x.startswith("'")),new)
    assert len(new | names)==416
    whole = runpy.run_path(str(ROOT/"preserve_lean/verify.py"))
    audit = raw("preserve_lean/verified.txt")
    assert sha256(audit).hexdigest()=="87c1f0eeb0458e921745756a5f48ec114dd856b7c82a559863d4f7968be2e79b"
    lines = audit.decode().splitlines()
    assert lines[0]==b_log[0] and lines[-1]=="PASS modules=1 unique_theorems=42 axiom_reports=42"
    _, protected = whole["source"]()
    whole["reports"]("\n".join(x for x in lines if x.startswith("'")),protected)
    assert len(new | names | protected)==458
    union=new | names | protected
    for folder,n,digest in (("bridge_lean",49,"1be15e26da61a55d0d62ceb840eb33aee5b659fbc4ffb1cfef9b65a8fb67ef09"),
                            ("stability_lean",47,"8aca8050d5641d57c15d2fd1aec92ca2a15219a6611373d5b8eedfc62441b62e")):
        module=runpy.run_path(str(ROOT/folder/"verify.py"))
        log=raw(folder+"/verified.txt")
        assert sha256(log).hexdigest()==digest
        lines=log.decode().splitlines()
        assert lines[0]==b_log[0] and lines[-1]==f"PASS modules=1 unique_theorems={n} axiom_reports={n}"
        _,defs=module["source"]()
        assert len(defs)==n and not union & defs
        module["reports"]("\n".join(x for x in lines if x.startswith("'")),defs)
        union.update(defs)
    assert len(union)==554
    print("PASS 17 Lean modules, 554 theorem declarations including lemmas, two definitions (logs, not a new build)")


def check_corpus():
    fresh = obj("fresh/results")
    expanded = obj("passage/results")
    kept = obj("passage/repair")
    lock = obj("fresh/lock")
    assert fresh["lock_sha256"]==sha256(raw("fresh/lock.json")).hexdigest()
    for files,base in [(lock["protocol_and_sources"],""),(expanded["precommitted"],""),
                       (kept["predeclared"],"passage/")]:
        for name,expected in files.items():
            assert sha256(raw(base+name)).hexdigest()==expected,name
    source=fresh["source"]
    assert (source["scored_nonfirst"],source["dialogues"],source["first_passages"])==(399,86,8546)
    main = fresh["results"]["static.F"]
    assert main["comparisons"]["X.D-O.D"]["ci_dialog"][0]<0
    assert list(main["X_misses"].values())==[313,14,18,37]
    for mode,old,new,group,repaired,whole in [("static.F",13,17,31,30,994),("rolling.F",24,35,67,65,1048)]:
        orig,after,safe = (a["results"][mode] for a in (fresh,expanded,kept))
        assert orig["hits"]["O.D"]==old and orig["hits"]["X.D"]==after["hits"]["X.D"]==new
        assert after["hits"]["P.XG"]==group
        assert safe["summary"]["original"]["hit"]==new
        k = safe["summary"]["keep.strict"]
        assert (k["hit"],k["whole"],k["empty"])==(repaired,whole,1)
        assert not any(k[q] for q in ("dropped","extra","word_increase","sentence_increase"))
        d = safe["versus_original"]["keep.strict"]
        assert d["loss"]==0 and d["win"]==d["net"]==repaired-new
    print("PASS InSCIt primary result 13->17 (CI crosses zero), post hoc strict repair 17->30 and 35->65")
    c = obj("confirm/results")["results"]
    assert c["n"]==1168
    assert sorted(m["hits"] for m in c["methods"].values())==[42,69,71]
    pair = c["comparisons"]["keep.strict minus F"]
    assert (pair["win"],pair["loss"])==(29,0) and pair["ci_dialog"][0]>0
    print("PASS separate InSCIt split (1,168) 42->71, direct whole 69")
    assert obj("reference/recheck")["cohorts"]["all"]["F_minus_W"]["capped_delta"]==782
    assert obj("reference/matched")["train"]["groups"]["all"]["delta"]==609


def check_math():
    r = obj("boundary_audit/certificates")
    assert sum(v["solves"] for v in r)==5193
    assert [v["nchoices"] for v in r]==[22,42,42]
    assert [v["real"] for v in r]==["5/6","2/3","4/5"]
    assert [v["pair"] for v in r]==["6/7","3/4","5/6"]
    sys.path.insert(0,str(ROOT/"mixed"))
    front = runpy.run_path(str(ROOT/"mixed/frontier.py"))
    assert [front["verify"](h)[0] for h in (4,5,6)]==[6,3,5]
    sys.path.pop(0)
    wide = runpy.run_path(str(ROOT/"wide/solve.py"))
    assert len(obj("wide/certificates"))==3
    for row,v in zip(obj("wide/certificates"),r):
        assert wide["verify"](row)==(F(v["real"]),F(v["real"]))
    rows = obj("wide/scale_full")["instances"]
    assert len(rows)==12 and all(r["closed"] for r in rows)
    assert rows[-1]["bounds"]==["59/15"]*2
    band = obj("band_lp/results")
    assert band["all_within_tolerance"] and band["lp_solver_checks"]==183
    i = band["illustration"]
    scales = runpy.run_path(str(ROOT/"band_lp/scale.py"))
    projected = scales["verify_projection"](i["original_instance"],i["projection"])
    assert sum(projected["start_mass"])==sum(projected["end_mass"])==6
    assert scales["scaled_recommend"](i["original_instance"],6)["original_problem"]==i["certificate"]
    assert F(i["certificate"]["additive_suboptimality_at_most"])==F(67,225012)
    print("PASS every-width solver and exact projection certificate; all three quantitative tradeoffs")


def check_answer():
    reader=obj("reader/results")
    risk=obj("reader_risk/results")
    assert sha256(raw("reader/results.json")).hexdigest()=="ad43bd4e8ea76838ca8604a634816575204eee8d9d1877844051705e6f4ffbce"
    assert sha256(raw("reader_risk/results.json")).hexdigest()=="80a20e577e849bac8dabfcf8e4c5c5d44cd0aba3c5b32552ff870f7dc54ef718"
    for files in (obj("reader/lock")["files"],obj("reader_risk/lock")):
        for name,digest in files.items():
            assert sha256(raw(name)).hexdigest()==digest,name
    logs=obj("reader_audit/logits")["datasets"]
    fixed=obj("reader_risk_audit/fixed")["datasets"]
    checks=obj("reader_risk_audit/bounds")["datasets"]
    assert sum(o["legal_spans"] for o in logs.values())==447185864
    assert sum(o["windows"] for o in logs.values())==50087
    for tag,total,n,delta,small,other in [("quac",6354,4935,0.881253,2081,2709),
                                         ("coqa",7483,2588,2.137558,1704,4900)]:
        a,b=reader["results"][tag],risk["results"][tag]
        assert logs[tag]["all_equal"] and a["n"]==b["n"]==n
        assert a["confirm_lower_positive"] and not b["main_lower_positive"]
        s=a["paired"]["X.D minus O.D"]["F1"]
        tie=a["paired"]["X.D minus X.I"]["F1"]["ci95"]
        assert s["delta"]==delta and s["ci975"][0]>0 and tie[0]<0<tie[1]
        assert b["strict_private_benefit"]==small
        assert b["models"]["joint"]["complete_hits"]==a["models"]["X.D"]["hits"]
        assert b["models"]["minimax"]["regret_percent"]>b["models"]["private"]["regret_percent"]
        assert b["paired"]["private minus minimax"]["F1"]["ci975"][0]<0
        assert checks[tag]["checked_exact_bounds"]==fixed[tag]["total"]==total
        assert checks[tag]["certified_by_integer_rounding"]==fixed[tag]["integral_lower_bound"]==total-other
        assert fixed[tag]["closed_equal_optimum"]==fixed[tag]["same_selection"]==other
    exp=obj("rolling_confirm/carry")
    assert exp["hits"]==dict(originalF=42,fixed=71,union=126,carry=80,direct0=133)
    assert exp["slack"]["ceiling"]==81
    print("PASS answer diagnostics and 13,837 pure and mixed choices; independent rolling comparisons")


def check_approx():
    audit=obj("additive_audit/checks")["game"]
    assert audit["games"]==81 and audit["checked_rounds"]==919
    summary=obj("additive_stress/results")["summary"]
    assert [summary["all"][k] for k in ("runs","raw_closed","polished_closed","flex_closed")]==[161,0,54,100]
    assert summary["perturbation"]["closed_but_suboptimal"]==22
    flex=json.loads(run("next/additive/flex.py"))
    assert flex["fixed_grid_gap"]=="1/864" and flex["final"]["original_value_bounds"]==["2/15"]*2
    cert=json.loads(run("next/additive/advantage.py"))
    assert cert["guaranteed_decrease"]=="7/768"
    print("PASS denominator obstruction, exact 2/15 closure and guaranteed 7/768 improvement over pure choices")


def run(cmd,stdlib=True,verbose=False):
    args = [sys.executable]+(["-I","-S"] if stdlib else [])+["-B","-X","utf8"]
    with tempfile.TemporaryDirectory(prefix="evidence-tests-") as temp:
        env = dict(os.environ,NUMBA_CACHE_DIR=temp,HF_HUB_OFFLINE="1",TRANSFORMERS_OFFLINE="1")
        result = subprocess.run(args+cmd.split(),cwd=ROOT.parent,env=env,encoding="utf8",
                                capture_output=not verbose,errors="replace")
    if result.returncode:
        raise RuntimeError(f"{cmd} failed\n{result.stdout}\n{result.stderr}")
    return result.stdout or ""


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tests",action="store_true",help="additional scientific Python tests; see requirements.txt")
    args = p.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        p.error("Run without optimization; assertions are required.")
    if (ROOT/"MANIFEST.sha256").is_file():
        run("next/release.py",verbose=True)
    result = run("next/verify.py")
    assert result.splitlines()==raw("replay.txt").decode("utf8").splitlines()
    print("PASS previous check suite exactly reproduced the reference output")
    check_lean()
    check_corpus()
    check_math()
    check_answer()
    check_approx()
    print("Checks without training, corpus files or an external model:",flush=True)
    for cmd in ("next/boundary_audit/verify.py","next/scaling_audit/check.py","next/wide/test_wide.py",
                "next/wide/solve.py --verify next/wide/large_certificates.json",
                "next/passage/test_preserve.py","next/confirm/test_confirm.py",
                "next/rolling_confirm/test_rolling.py","next/reader/lock.py","next/reader_audit/offline.py",
                "next/reader_risk_audit/offline.py","next/reader_risk_audit/fixed.py --offline",
                "next/additive/test_scheme.py","next/additive_audit/check.py",
                "next/additive_stress/stress.py --medium-only","next/test_portal.py"):
        run(cmd)
        print("PASS",cmd,flush=True)
    if args.tests:
        for cmd in ("next/verify.py --tests","next/band_lp/validate.py","next/scaling_audit/check.py --network",
                    "next/wide/test_wide.py --compare-three","next/fresh/test_fresh.py",
                    "next/passage/test_whole.py","next/additive/test_scheme.py --lp",
                    "next/reader_audit/test_reader_audit.py","next/reader_risk_audit/test_risk.py"):
            run(cmd,stdlib=False)
            print("PASS",cmd,flush=True)
    print("PASS offline suite. Browser, dataset and Lean replays are separate.")


if __name__=="__main__":
    main()
