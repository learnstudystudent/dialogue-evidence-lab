"""Compile IsolatedGain from a clean directory, check axioms, replay the Lean kernel."""
import argparse
import os
import re
import subprocess
import tempfile
from hashlib import sha256
from pathlib import Path


MODULE = "IsolatedGain"
SOURCE = Path(__file__).with_name(f"{MODULE}.lean")
EXPECTED = {
    "no_adjacent", "feasible_bound", "best_feasible", "gain_le_best",
    "gain_best", "upper_bound", "gap_swap", "lower_bound",
    "attain_upper", "attain_lower", "left_update", "right_update",
    "update_nonneg", "center_zero", "update_inside", "update_compatible",
    "crossing_diff", "constant_of_prev", "crossing_anchor", "crossing_same",
    "compatible_update", "update_injective", "compatible_iff", "isolated_identity",
    "row_change", "score_change", "gap_change", "gap_bounds",
    "gap_maximum", "gap_minimum", "normalize_nonneg", "normalize_canonical",
    "normalize_inside", "compatible_normalize", "canonical_unique", "normalize_same",
    "guaranteed_iff", "possible_iff",
}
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
    with tempfile.TemporaryDirectory(prefix="isolated-gain-check-") as temp:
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
        src = Path(temp) / SOURCE.name
        src.write_bytes(SOURCE.read_bytes())
        record(f"{src.name} sha256={sha256(src.read_bytes()).hexdigest()}")
        check_reports(run("lean", "-j", "2", "-o", f"{MODULE}.olean", src.name))
        replay = run("leanchecker", "--verbose", MODULE)
        if f"replaying {MODULE}" not in replay.splitlines():
            raise RuntimeError("Missing kernel replay marker")
        if SOURCE.read_bytes() != src.read_bytes():
            raise RuntimeError("Source changed during verification")
        record(f"PASS modules=1 axiom_reports={len(EXPECTED)}")
    if args.log:
        args.log.write_bytes(("\n".join(lines) + "\n").encode("utf-8"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, help="directory with lean and leanchecker")
    parser.add_argument("--mathlib-path", type=Path, help="file containing a compiled LEAN_PATH")
    parser.add_argument("--log", type=Path, help="record successful verification after replay")
    verify(parser.parse_args())
