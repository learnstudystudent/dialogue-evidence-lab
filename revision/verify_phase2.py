"""Phase 2 independent runner. No cloud services or downloads."""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parent
DAG="Effect Recover Criterion Observe Direct Structural Realize Width FinalWidth".split()
FIELD=["FieldCriterion","FieldWidth"]
REPORTS=ROOT/"reports"


def main(opts):
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE="1",PYTHONUTF8="1",PYTHONIOENCODING="utf-8")
    entries=["Python "+platform.python_version()]
    def run(msg,args,*,cwd=ROOT):
        p=subprocess.run(args,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                         env=env,encoding="utf-8",timeout=300)
        out=p.stdout.strip()
        entries.append(f"\n[{msg}] exit={p.returncode}\n{out}")
        if p.returncode:
            raise RuntimeError(entries[-1])
        print("PASS",msg,flush=True)
        return out
    def tool(name):
        if not opts.lean_bin:
            return name
        return str(opts.lean_bin.resolve()/(name+(".exe" if os.name=="nt" else "")))

    py=[sys.executable,"-B"]
    if opts.lean or opts.lean_bin or opts.mathlib_paths:
        run("Lean version",[tool("lean"),"--version"])
        with TemporaryDirectory() as tmp:
            here=Path(tmp)
            for folder,modules in (("dag",DAG),("field",FIELD+(['RealDAG'] if opts.mathlib_paths else []))):
                root=here/folder
                root.mkdir()
                env["LEAN_PATH"]=str(root)
                for module in modules:
                    if module=="RealDAG":
                        env["LEAN_PATH"]+=os.pathsep+opts.mathlib_paths.read_text(encoding="utf-8-sig").strip()
                    src=ROOT/"formal"/folder/(module+".lean")
                    if re.search(r'\b(?:sorry|axiom|admit|sorryAx|native_decide)\b',src.read_text("utf8")):
                        raise ValueError("unapproved placeholder in "+src.name)
                    shutil.copyfile(src,root/src.name)
                    out=run(module,[tool("lean"),"-j","2","-o",module+".olean",src.name],cwd=root)
                    if "sorryAx" in out or "error:" in out or "declaration uses" in out:
                        raise ValueError(out)
                    axioms=re.findall(r"depends on axioms: \[(.*?)\]",out)
                    if len(axioms)!=src.read_text("utf8").count("#print axioms"):
                        raise ValueError("unexpected axiom report "+module)
                    for names in axioms:
                        if set(names.split(", ")) - {"propext","Quot.sound","Classical.choice"}:
                            raise ValueError(names)
                    run("replay "+module,[tool("leanchecker"),"--verbose",module],cwd=root)
            shutil.copyfile(ROOT/"formal/field/generate.py",here/"field/generate.py")
            run("generate field version in scratch",py+[str(here/"field/generate.py")])
            for module in FIELD:
                if (here/"field"/(module+".lean")).read_text("utf8")!=(ROOT/"formal/field"/(module+".lean")).read_text("utf8"):
                    raise ValueError("fields out of sync")
        env.pop("LEAN_PATH")
    run("unit",py+["-m","unittest","discover","-v"])
    out=run("exact DAG runtime",py+["-m","phase2.linear_audit"])
    if json.loads(out)!=json.loads((REPORTS/"linear.json").read_text("utf8")):
        raise ValueError("linear results changed")
    run("oracle recovery",py+["review/cross/check_recovery.py"])
    run("fixed single parent predictions",py+["experiments/verify_models.py"])
    run("fixed multi parent predictions",py+["experiments/multi.py","--verify-only"])
    from phase2.score import score
    metrics,rows=score()
    if metrics!=json.loads((REPORTS/"model_scores.json").read_text("utf8")):
        raise ValueError("scores differ")
    if rows!=[json.loads(x) for x in (REPORTS/"model_cases.jsonl").read_text("utf8").splitlines()]:
        raise ValueError("cases differ")
    entries.append("\n[rescored results]\n"+json.dumps(metrics,ensure_ascii=False,indent=2))
    if opts.log:
        opts.log.write_text("\n".join(entries)+"\n",encoding="utf8")
    print("PASS all selected checks, including every archived score.")


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--lean",action="store_true")
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--mathlib-paths",type=Path,help="a file containing the Mathlib LEAN_PATH")
    p.add_argument("--log",type=Path)
    main(p.parse_args())
