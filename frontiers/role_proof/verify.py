"""Compile and kernel-replay the exact-intersection criterion in a fresh directory."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
SOURCE = HERE / "JointRole.lean"
EXPECTED = {
    "necessary", "witness_works", "joint_iff",
    "single_necessary", "singleWitness_works", "single_joint_iff",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def verify(opts):
    log = []

    def record(text):
        print(text, flush=True)
        log.append(text)

    mathlib = (opts.mathlib_path.read_text(encoding="utf-8-sig").strip()
               if opts.mathlib_path else os.environ.get("LEAN_PATH", ""))
    if not mathlib:
        raise ValueError("Pass --mathlib-path or set LEAN_PATH to compiled Mathlib.")
    with tempfile.TemporaryDirectory(prefix="joint-role-check-") as work:
        env = dict(os.environ, LEAN_PATH=work + os.pathsep + mathlib)

        def run(exe, *args):
            cmd = str(opts.lean_bin.resolve() / exe) if opts.lean_bin else exe
            proc = subprocess.run([cmd, *args], cwd=work, env=env,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  encoding="utf-8", timeout=300)
            out = proc.stdout.strip()
            if out:
                record(out)
            if proc.returncode != 0:
                raise RuntimeError(f"{exe} failed ({proc.returncode})")
            if "warning:" in out or "sorry" in out:
                raise RuntimeError(f"{exe} emitted an unexpected diagnostic")
            return out

        run("lean", "--version")
        src = Path(work) / SOURCE.name
        shutil.copyfile(SOURCE, src)
        record(f"{src.name} sha256={sha256(src.read_bytes()).hexdigest()}")
        out = run("lean", "-j", "2", "-o", "JointRole.olean", src.name)
        reports = re.findall(r"^'JointRole\.(\w+)' depends on axioms: \[(.*?)\]$", out, re.M)
        if len(reports) != len(EXPECTED) or {name for name, _ in reports} != EXPECTED:
            raise ValueError("Axiom reports missing or duplicated")
        for name, ax in reports:
            extra = {x.strip() for x in ax.split(",")} - ALLOWED
            if extra:
                raise ValueError(f"Unapproved axioms for {name}: {extra}")
        replay = run("leanchecker", "--verbose", "JointRole")
        if "replaying JointRole" not in replay.splitlines():
            raise RuntimeError("Missing kernel replay marker for JointRole")
        record(f"PASS modules=1 axiom_reports={len(reports)}")

    if opts.log:
        opts.log.write_text("\n".join(log) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean-bin", type=Path, help="directory with lean and leanchecker")
    parser.add_argument("--mathlib-path", type=Path, help="text file with compiled Mathlib LEAN_PATH")
    parser.add_argument("--log", type=Path)
    verify(parser.parse_args())
