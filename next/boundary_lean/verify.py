"""Replay WidthBoundary alone or, with --all, all nine modules.

This verifier extends ../mixed_lean/verify.py without changing that file."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile


NEXT = Path(__file__).resolve().parent.parent
# Paths are relative, hashes use LF normalization so Windows and Unix checkouts agree.
# The order places VisibleRoof before PathBudget and IsolatedGain before Packing.
MODULES = [
    ("interval", "IntervalCode", 24, "6fca3b1c06001e111284e70caf0e56453bbfb845204039962c29c0888ea611ce"),
    ("roof", "VisibleRoof", 42, "21d65214db2f32a2bbdd841754edbdae288fc0a3991b5deda0f59bde3351d91a"),
    ("path", "PathBudget", 32, "7221a7ab0ae04d5f74ed13322c594e6cc3cc3574f75bbbd15b078bf5ffd310f8"),
    ("coupling", "RankCoupling", 32, "aa92a826f94d45b87204970e9ea771bf1356b5a028b75e96374e58fba0352865"),
    ("isolation", "IsolatedGain", 38, "beacf022a898e9666d394c86720eb8dc2b71f30bd41b6821a881f6642b33b357"),
    ("regret", "RegretBranch", 28, "0725261052bd277bd7d391bb26a4924d4dcc0f69c089876bd55000668dfd11b1"),
    ("packing", "Packing", 40, "e6b3f311455bbac55be2c8c9d58f721fce36ed7b7d633691ca9df9bd15b34bbe"),
    ("mixed", "HiddenDraw", 62, "eb3b6d61c1adf1a47ca8d4e1a365d082f7bc88c854b66c0c7cb2e8175d2d9544"),
    ("boundary", "WidthBoundary", 41, "8a54ebe0c35f92c2163b28117053a0e6e3d059b2fbebb91218aea48a2470e0ab"),
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$")


def snapshot(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


def declared(module, raw, count):
    namespace = module + (".Game" if module == "RegretBranch" else "")
    names = re.findall(r"^theorem (\w+)\b", raw.decode("utf-8"), flags=re.MULTILINE)
    theorems = {f"{namespace}.{name}" for name in names}
    if len(theorems) != count or len(names) != count:
        raise ValueError(f"Unexpected theorem inventory for {module}")
    definitions = ({"VisibleRoof.profileEquiv", "VisibleRoof.boundedEquiv"}
                   if module == "VisibleRoof" else set())
    return theorems, definitions


def check_axioms(output, expected):
    seen = set()
    for row in output.splitlines():
        if not row.strip():
            continue
        report = REPORT.fullmatch(row)
        if not report:
            raise RuntimeError(f"Unexpected Lean diagnostic: {row}")
        name, axioms = report.groups()
        if name not in expected or name in seen:
            raise RuntimeError(f"Unexpected or duplicate declaration: {name}")
        seen.add(name)
        extra = {a.strip() for a in (axioms or "").split(",") if a.strip()} - ALLOWED
        if extra:
            raise RuntimeError(f"Unexpected axioms in {name}: {extra}")
    if expected != seen:
        raise RuntimeError(f"Missing axiom reports: {expected - seen}")


def verify(args):
    paths = (args.mathlib_path.read_text(encoding="utf-8-sig").strip()
             if args.mathlib_path else os.environ.get("LEAN_PATH", ""))
    if not paths:
        raise ValueError("Supply --mathlib-path or set LEAN_PATH to compiled Mathlib.")
    roots = [str(Path(p).resolve()) for p in paths.split(os.pathsep) if p]
    log = []
    chain = {"WidthBoundary"}
    modules = [row for row in MODULES if args.all or row[1] in chain]

    def record(text):
        print(text, flush=True)
        log.append(text)

    theorems, definitions = set(), set()
    with tempfile.TemporaryDirectory(prefix="width-boundary-lean-") as directory:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([directory, *roots]))

        def run(name, *options):
            exe = str(args.lean_bin.resolve() / name) if args.lean_bin else name
            proc = subprocess.run([exe, *options], cwd=directory, env=env, timeout=600,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  encoding="utf-8")
            out = proc.stdout.strip()
            if proc.returncode or "warning:" in out or "sorry" in out:
                raise RuntimeError(f"{name} ({proc.returncode}):\n{out}")
            return out

        version = run("lean", "--version")
        record(version)
        if "version 4.36.0," not in version:
            raise RuntimeError("Expected Lean 4.36.0")
        for folder, module, count, digest in modules:
            source = NEXT / f"{folder}_lean" / f"{module}.lean"
            raw = snapshot(source)
            if sha256(raw).hexdigest() != digest:
                raise ValueError(f"Source differs from recorded snapshot: {module}")
            local, extra = declared(module, raw, count)
            if (theorems | definitions) & (local | extra):
                raise RuntimeError(f"Duplicate fully qualified declaration in {module}")
            src = Path(directory) / source.name
            src.write_bytes(raw)
            compiled = run("lean", "-j", "2", "-o", f"{module}.olean", src.name)
            check_axioms(compiled, local | extra)
            replay = run("leanchecker", "--verbose", module)
            if f"replaying {module}" not in replay.splitlines():
                raise RuntimeError(f"Missing replay marker for {module}")
            theorems.update(local)
            definitions.update(extra)
            record(f"{module}.lean sha256_lf={digest}")
            record(f"replaying {module}")
            if module == "WidthBoundary":
                record(compiled)
            record(f"PASS {module} theorems={len(local)} definitions={len(extra)}")
        for folder, module, _, digest in modules:
            source = NEXT / f"{folder}_lean" / f"{module}.lean"
            if sha256(snapshot(source)).hexdigest() != digest:
                raise ValueError(f"Source changed during verification: {module}")
        record(f"PASS modules={len(modules)} unique_theorems={len(theorems)} "
               f"checked_definitions={len(definitions)} axiom_reports={len(theorems | definitions)}")
    if args.log:
        args.log.write_bytes(("\n".join(log) + "\n").encode("utf-8"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, help="directory with lean and leanchecker")
    parser.add_argument("--mathlib-path", type=Path, help="file containing a compiled LEAN_PATH")
    parser.add_argument("--all", action="store_true", help="replay all nine Lean modules")
    parser.add_argument("--log", type=Path, help="log written only after every replay passes")
    verify(parser.parse_args())
