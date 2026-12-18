"""Compile Packing from a clean directory, check axioms, replay the Lean kernel."""
import argparse
import os
import re
import subprocess
import tempfile
from hashlib import sha256
from pathlib import Path


MODULE = "Packing"
SOURCE = Path(__file__).with_name(f"{MODULE}.lean")
EXPECTED = {
    "signed_inside", "signed_score", "score_nonneg", "score_le_total",
    "signed_score_nonneg", "row_ending", "score_eq_prefix", "bit_cut",
    "prefix_eq_cut", "signed_prefix_nonneg", "bonus_nonneg", "bonus_interior",
    "bonus_identity", "rival_score", "rival_prefix_nonneg", "one_pass",
    "regret_eq", "force_interior", "forced_score", "forced_full",
    "force_threshold", "forced_solver", "observed_start", "observed_next",
    "observed_congr", "assign_clean", "step_reachable", "step_fits",
    "dominates_step", "proposal_iff", "kept_dominates", "layer_reachable",
    "layer_dominates", "layer_same_key", "state_optimal", "dynamic_max",
    "layer_nonneg", "packed_max", "packed_regret", "packed_forced",
}
BASE = SOURCE.parent.parent / "isolation_lean" / "IsolatedGain.lean"
BASE_SHA256 = "beacf022a898e9666d394c86720eb8dc2b71f30bd41b6821a881f6642b33b357"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_reports(output):
    pattern = rf"^'{MODULE}\.(\w+)' depends on axioms: \[(.*?)\]$"
    reports = re.findall(pattern, output, flags=re.MULTILINE)
    plain = rf"^'{MODULE}\.(\w+)' does not depend on any axioms$"
    reports += [(name, "") for name in re.findall(plain, output, flags=re.MULTILINE)]
    if len(reports) != len(EXPECTED) or {n for n, _ in reports} != EXPECTED:
        raise ValueError("Missing, duplicated or unexpected axiom reports")
    for theorem, axioms in reports:
        extra = {ax.strip() for ax in axioms.split(",") if ax.strip()} - ALLOWED
        if extra:
            raise ValueError(f"Unapproved axioms in {theorem}: {extra}")


def verify(args):
    lines = []

    def record(text):
        print(text, flush=True)
        lines.append(text)

    paths = (args.mathlib_path.read_text(encoding="utf-8-sig").strip()
             if args.mathlib_path else os.environ.get("LEAN_PATH", ""))
    if not paths:
        raise ValueError("Supply --mathlib-path or set LEAN_PATH to compiled Mathlib.")
    roots = [str(Path(p).resolve()) for p in paths.split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix="packing-check-") as temp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([temp, *roots]))

        def run(name, *options):
            exe = str(args.lean_bin.resolve() / name) if args.lean_bin else name
            proc = subprocess.run([exe, *options], cwd=temp, env=env, timeout=600,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  encoding="utf-8")
            out = proc.stdout.strip()
            if out:
                record(out)
            if proc.returncode or "warning:" in out or "sorry" in out:
                raise RuntimeError(f"{name} returned {proc.returncode} or unexpected diagnostics")
            return out

        version = run("lean", "--version")
        if "version 4.36.0," not in version:
            raise RuntimeError("Expected Lean 4.36.0")
        base = Path(temp) / BASE.name
        base.write_bytes(BASE.read_bytes())
        digest = sha256(base.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        if digest != BASE_SHA256:
            raise ValueError("Dependency changed. Reverify IsolatedGain before updating the pin.")
        record(f"{base.name} sha256={digest}")
        base_out = run("lean", "-j", "2", "-o", "IsolatedGain.olean", base.name)
        if base_out.count("'IsolatedGain.") != 38:
            raise ValueError("Missing IsolatedGain axiom reports")
        if "replaying IsolatedGain" not in run("leanchecker", "--verbose", "IsolatedGain").splitlines():
            raise RuntimeError("Missing kernel replay marker for IsolatedGain")
        src = Path(temp) / SOURCE.name
        src.write_bytes(SOURCE.read_bytes())
        record(f"{src.name} sha256={sha256(src.read_bytes()).hexdigest()}")
        check_reports(run("lean", "-j", "2", "-o", f"{MODULE}.olean", src.name))
        replay = run("leanchecker", "--verbose", MODULE)
        if f"replaying {MODULE}" not in replay.splitlines():
            raise RuntimeError("Missing kernel replay marker")
        if SOURCE.read_bytes() != src.read_bytes() or BASE.read_bytes() != base.read_bytes():
            raise RuntimeError("Source changed during verification")
        record(f"PASS modules=2 axiom_reports={38 + len(EXPECTED)} dependency=38 local={len(EXPECTED)}")
    if args.log:
        args.log.write_bytes(("\n".join(lines) + "\n").encode("utf-8"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, help="directory with lean and leanchecker")
    parser.add_argument("--mathlib-path", type=Path, help="file containing a compiled LEAN_PATH")
    parser.add_argument("--log", type=Path, help="record successful verification after replay")
    verify(parser.parse_args())
