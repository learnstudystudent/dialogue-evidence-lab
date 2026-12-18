"""Replay direction audit and frozen results locally. No model downloads or calls.

The default verifies predictions, the solver smoke suite, the case-level
reclassification, and all matched-candidate controls. --full also exercises
phase 2 and the large solver suite. --public requires cached public datasets.
Use formal/check_all.py separately to rebuild and replay Lean declarations.
"""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
INDEPENDENT = (
    "research/probes/check.py", "research/probes/check_batches.py",
    "review/batch-audit/audit.py", "review/affine-prior/check.py",
    "review/antichain/check.py", "review/antichain/check_engine.py",
    "review/calibration/check.py", "review/calibration/check_engine.py",
    "review/marked/check_confirm.py", "review/marked/check_examples.py",
    "review/marked/check_exceptions.py", "review/marked/check_projection.py",
)
PUBLIC = (
    "phase3.coverage", "publiceval.score", "publiceval.tolerance",
    "publiceval.slot_score", "publiceval.replicate", "publiceval.compare",
    "publiceval.referral_score", "publiceval.referral_groups", "publiceval.refcompare",
    "publiceval.fragility", "publiceval.referrals.audit", "publiceval.refconfidence.audit",
    "publiceval.multiwoz.audit",
)


def integrity():
    manifest=ROOT/"SHA256SUMS.txt"
    if not manifest.exists():
        return
    lines=manifest.read_text("utf8").splitlines()
    for line in lines:
        digest, name=line.split("  ",1)
        p=(ROOT/name).resolve()
        if not p.is_relative_to(ROOT) or hashlib.sha256(p.read_bytes()).hexdigest()!=digest:
            raise ValueError("package digest mismatch "+name)
    print("PASS manifest",len(lines),flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full",action="store_true")
    parser.add_argument("--public",action="store_true")
    parser.add_argument("--independent",action="store_true")
    parser.add_argument("--log",type=Path)
    args=parser.parse_args()
    integrity()
    tasks=[
        "experiments/phase3/audit.py", "-m experiments.strong.infer --verify-only",
        "experiments/crosswoz/audit.py", "-m experiments.strong.requests4 --verify-only",
        "-m publiceval.slots.audit", "-m publiceval.baselines.audit",
        "-m phase3.score","-m phase3.confirm_experiment","-m phase3.direction",
        "-m phase3.build_audit", "-m phase3.risk_experiment",
        "-m phase3.validate_history" + (" --full" if args.full else ""),
        "-m phase3.suite" + (" --full" if args.full else ""),
    ]
    if args.full:
        tasks.append("verify_phase2.py")
    if args.independent:
        tasks.extend(INDEPENDENT)
    if args.public:
        tasks.extend("-m "+m for m in PUBLIC)
    env=dict(os.environ, PYTHONUTF8="1", PYTHONIOENCODING="utf-8",
             PYTHONHASHSEED="0", PYTHONDONTWRITEBYTECODE="1",
             HF_HUB_OFFLINE="1", TRANSFORMERS_OFFLINE="1")
    env.pop("PYTHONOPTIMIZE",None)
    entries=[]
    def emit(s):
        print(s,flush=True)
        entries.append(s)
    for task in tasks:
        proc=subprocess.run([sys.executable,"-B","-X","utf8",*task.split()],
             cwd=ROOT,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
             encoding="utf-8",errors="replace")
        if proc.returncode:
            print(proc.stdout[-2600:],file=sys.stderr)
            raise SystemExit("FAILED "+task)
        emit("PASS "+task)
    emit(f"PASS {len(tasks)} checks. full={args.full} independent={args.independent} public={args.public}")
    if args.log:
        args.log.write_bytes(("\n".join(entries)+"\n").encode())


if __name__ == "__main__":
    main()
