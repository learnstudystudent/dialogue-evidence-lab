"""Portable acceptance runner, only the Python standard library by default."""
import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
REPORTS = ROOT / "reports"


def verify(opts):
    env = dict(os.environ, PYTHONUTF8="1", PYTHONIOENCODING="utf-8", PYTHONDONTWRITEBYTECODE="1")
    entries = ["Python " + platform.python_version()]

    def run(label, cmd, cwd=ROOT):
        p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, encoding="utf8", timeout=300)
        out = p.stdout.strip()
        entries.append(f"\n[{label}] exit={p.returncode}\n{out}")
        if p.returncode:
            raise RuntimeError(entries[-1])
        print("PASS", label, flush=True)
        return out

    py = [sys.executable, "-B"]
    run("unit", py + ["-m", "unittest", "discover", "-v"])
    run("demo", py + ["dialogue.py"])
    run("count and codec", py + ["-m", "theory.verify"])
    for module, file, flags in [
        ("validation.exhaustive", "exhaustive.json", ["--codec", "--max-fields", "5"]),
        ("validation.clarify_audit", "clarify.json", []),
        ("validation.sequence", "sequence.json", []),
    ]:
        with tempfile.TemporaryDirectory() as temp:
            out = Path(temp) / file
            run(module, py + ["-m", module, *flags, "--out", str(out)])
            if json.loads(out.read_text("utf-8")) != json.loads((REPORTS / file).read_text("utf-8")):
                raise ValueError(f"result changed: {file}")
    run("linear DAG", py + ["review/check_dag.py"])
    if opts.lean or opts.lean_bin:
        def tool(name):
            if opts.lean_bin:
                return str(opts.lean_bin.resolve() / (name + (".exe" if os.name == "nt" else "")))
            return name
        with tempfile.TemporaryDirectory() as tmp:
            env["LEAN_PATH"] = tmp
            shutil.copyfile(ROOT / "formal/Revision.lean", Path(tmp) / "Revision.lean")
            run("version", [tool("lean"), "--version"], tmp)
            s = run("Lean", [tool("lean"), "-j", "2", "-o", "Revision.olean", "Revision.lean"], tmp)
            if "sorryAx" in s or s.count("depends on axioms") != 4:
                raise ValueError("unexpected axiom report")
            run("kernel replay", [tool("leanchecker"), "--verbose", "Revision"], tmp)
    if opts.corpus:
        s = run("SMCalFlow", py + ["-m", "validation.smcalflow"] +
                (["--download"] if opts.download else []))
        actual = json.loads(s)
        expected = json.loads((REPORTS / "smcalflow.json").read_text("utf-8"))
        for row in (actual, expected):
            row.pop("sklearn")
        if actual != expected:
            raise ValueError("SMCalFlow results changed")
    if opts.log:
        opts.log.write_text("\n".join(entries) + "\n", encoding="utf-8")
    print("All selected checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="lean and leanchecker on PATH")
    parser.add_argument("--lean-bin", type=Path, help="directory containing lean and leanchecker")
    parser.add_argument("--corpus", action="store_true", help="requires scikit-learn and SMCalFlow")
    parser.add_argument("--download", action="store_true", help="allow downloading missing data for --corpus")
    parser.add_argument("--log", type=Path)
    verify(parser.parse_args())
