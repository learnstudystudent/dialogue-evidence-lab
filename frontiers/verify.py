"""Replay audit in a clean scratch directory. No model or external actions.

Default only uses included files. With --public, fetch public data from pinned
sources and compare the regenerated aggregates. --cache reuses evidence/E5
and dialogue inputs already present in local .cache folders. Raw files are omitted
from the distributable archive. See README for the separate Lean verification.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HOME=Path(__file__).resolve().parent


def need(ok,why):
    if not ok:
        raise ValueError(why)


def integrity():
    path=HOME/"SHA256SUMS.txt"
    if not path.exists():
        return
    items=path.read_text("utf8").splitlines()
    for line in items:
        digest,name=line.split("  ",1)
        src=(HOME/name).resolve()
        need(src.is_relative_to(HOME) and sha256(src.read_bytes()).hexdigest()==digest,
             "manifest mismatch "+name)
    print("PASS manifest",len(items),flush=True)


def run(args):
    integrity()
    lines=[]
    with TemporaryDirectory(prefix="nlp-frontiers-") as tmp:
        scratch=Path(tmp)
        for folder in ("streaming","judging","review_judge","evidence","comparison","transfer","stream_check","review_rank","antichain","marker_transfer",
                       "dialogue_check","dialogue_history","dialogue_diagnostic","window_review","history_review"):
            d=HOME/folder
            if not d.exists():
                continue
            copy=scratch/folder
            copy.mkdir()
            for f in d.iterdir():
                if f.is_file() and f.suffix in (".py",".json",".md"):
                    shutil.copyfile(f,copy/f.name)
            if args.cache and folder in ("evidence","comparison","transfer","dialogue_history","dialogue_check") and (d/".cache").exists():
                shutil.copytree(d/".cache",copy/".cache")
        env=dict(os.environ,PYTHONUTF8="1",PYTHONDONTWRITEBYTECODE="1",PYTHONHASHSEED="0",
                 OMP_NUM_THREADS="1",OPENBLAS_NUM_THREADS="1",MKL_NUM_THREADS="1")
        env.pop("PYTHONOPTIMIZE",None)
        def invoke(folder,cmd,rebuild=""):
            cwd=scratch/folder
            if rebuild:
                out=cwd/rebuild
                previous=json.loads(out.read_bytes())
                # Work on the temporary copy only. Reject a no-op renderer.
                out.rename(cwd/("before-"+rebuild))
            result=subprocess.run([sys.executable,"-B","-X","utf8",*cmd.split()],cwd=cwd,
                                  env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                                  encoding="utf8",errors="replace")
            if result.returncode:
                print(result.stdout[-3200:],file=sys.stderr)
                raise SystemExit("FAILED "+folder+"/"+cmd)
            if folder=="window_review":
                need(json.loads(result.stdout)==json.loads((cwd/"checks.json").read_bytes()),"window solver mismatch")
            if rebuild:
                need(json.loads(out.read_bytes())==previous,"aggregate mismatch "+folder+"/"+rebuild)
            entry="PASS "+folder+"/"+cmd+(" + "+rebuild if rebuild else "")
            print(entry,flush=True)
            lines.append(entry)

        invoke("streaming","verify.py")
        invoke("judging","verify.py")
        invoke("review_judge","independent.py")
        invoke("evidence","check.py","checks.json")
        invoke("comparison","verify.py")
        invoke("comparison","cli_check.py")
        invoke("stream_check","run.py --test-only")
        invoke("comparison","marker_check.py")
        invoke("comparison","marker_check.py --principal")
        invoke("comparison","sidecar_cli.py")
        invoke("comparison","sidecar_test.py --test-only")
        invoke("review_rank","stress.py")
        invoke("antichain","verify.py")
        invoke("dialogue_history","guard.py")
        invoke("dialogue_history","expand.py check")
        invoke("window_review","verify.py")
        if args.public:
            invoke("streaming","experiment.py --check")
            invoke("judging","replay.py","results.json")
            invoke("judging","verify.py")
            invoke("evidence","audit.py --cache","summary.json")
            invoke("comparison","fetch_rank.py --fetch")
            invoke("comparison","compare.py")
            invoke("stream_check","run.py --check")
            invoke("transfer","recheck.py --cache","summary.json")
            invoke("comparison","sensitivity.py")
            invoke("comparison","marker_eval.py")
            invoke("comparison","marker_eval.py --principal")
            invoke("comparison","sidecar_test.py")
            invoke("review_rank","public.py")
            invoke("review_rank","marker_check.py")
            invoke("review_rank","principal_check.py")
            invoke("marker_transfer","check.py")
            invoke("comparison","validity.py")
            invoke("dialogue_check","check.py --public")
            invoke("dialogue_history","source.py --fetch")
            invoke("dialogue_history","experiment.py")
            invoke("dialogue_history","windows_eval.py")
            invoke("dialogue_history","controls.py")
            invoke("dialogue_history","recheck.py --public")
            invoke("dialogue_diagnostic","check.py")
            invoke("history_review","independent.py")
            invoke("history_review","neighbors.py")
            invoke("history_review","direction.py")
            invoke("history_review","matched.py")
        subprocess.run([sys.executable,"-B","-X","utf8","build_overview.py"],cwd=HOME,env=env,check=True)
        lines.append("PASS build_overview.py")
    lines.append(f"PASS {len(lines)} checks including public replay={args.public}")
    print(lines[-1])
    return lines


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--public",action="store_true")
    p.add_argument("--cache",action="store_true")
    p.add_argument("--log",type=Path)
    a=p.parse_args()
    lines=run(a)
    if a.log:
        a.log.write_bytes(("\n".join(lines)+"\n").encode())
