"""Build all compression modules from Lean source in an empty temporary directory."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
MARKED = [("Subsets", 3), ("Chains", 2), ("Kernel", 4), ("Edits", 3), ("Equivalence", 6)]
ACCESS = [("Spine", 2), ("SiteGraph", 3), ("Paths", 4), ("AccessCriterion", 4), ("Mandatory", 3)]
MODULES = [
    ("FieldCriterion", 7), *MARKED, ("Hitting", 3), *ACCESS,
    ("Lengths", 2), ("Contract", 2), ("Exceptions", 3), ("Shortest", 3),
    ("Slack", 4), ("Tight", 3), ("Branches", 5),
    ("Roles", 4), ("Ordinary", 5), ("BudgetCut", 4),
]


def verify(opts):
    log = []
    def record(data):
        log.append(data)
        print(data, flush=True)
    with tempfile.TemporaryDirectory(prefix="compressed-check-") as work:
        env = dict(os.environ, LEAN_PATH=work)
        def run(binary, *args):
            cmd = str(opts.lean_bin.resolve() / binary) if opts.lean_bin else binary
            ret = subprocess.run([cmd, *args], env=env, cwd=work, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, encoding="utf8", timeout=300)
            out = ret.stdout.strip()
            if out:
                record(out)
            if ret.returncode:
                raise RuntimeError(f"{binary} exited with {ret.returncode}")
            return out
        run("lean", "--version")
        jobs = MODULES + ([("RealCompressed", 4)] if opts.mathlib_path else [])
        for mod, count in jobs:
            if mod == "RealCompressed":
                env["LEAN_PATH"] += os.pathsep + opts.mathlib_path.read_text("utf-8-sig").strip()
            folder = HERE.parent / "field" if mod == "FieldCriterion" else HERE
            if (mod, count) in MARKED:
                folder = HERE.parent / "marked"
            if mod == "Hitting":
                folder = HERE.parent / "confirm"
            if (mod, count) in ACCESS:
                folder = HERE.parent / "access"
            src = folder / f"{mod}.lean"
            record(f"{src.name} sha256={sha256(src.read_bytes()).hexdigest()}")
            shutil.copyfile(src, Path(work) / src.name)
            text = run("lean", "-j", "2", "-o", f"{mod}.olean", src.name)
            ax = [line for line in text.splitlines() if "depends on axioms:" in line]
            free = [line for line in text.splitlines() if "does not depend on any axioms" in line]
            if len(ax) + len(free) != count or "sorry" in text or "warning:" in text:
                raise ValueError(f"unexpected output count or warning for {mod}")
            for item in ax:
                names = item.split("depends on axioms:", 1)[1].strip().strip("[]").split(", ")
                if set(names) - {"propext", "Classical.choice", "Quot.sound"}:
                    raise ValueError(f"unexpected axioms: {names}")
            replay = run("leanchecker", "--verbose", mod)
            if f"replaying {mod}" not in replay:
                raise RuntimeError(f"missing kernel replay marker for {mod}")
        record(f"PASS modules={len(jobs)} axiom_reports={sum(x[1] for x in jobs)}")
    if opts.log:
        opts.log.write_text("\n".join(log) + "\n", encoding="utf8", newline="\n")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--lean-bin", type=Path, help="lean and leanchecker directory")
    cli.add_argument("--mathlib-path", type=Path, help="optional text file containing LEAN_PATH for Mathlib")
    cli.add_argument("--log", type=Path)
    verify(cli.parse_args())
