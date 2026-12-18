"""Recreate the packed certificates, compile the five Lean modules and replay each kernel proof."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
GENERATOR = "bd962ca1ce2b9b75722b626299b03e3b723910f1dff1cea9bd46699e1fc364dd"
MODULES = [
    ("SixSpec", 0, "03de6a26fe74b714bcd252d915d1e470b50607fb8a682b8d51ef0553d2d8a5b6"),
    ("SixData", 3, "193701e7d906b1b36124e8814e6741f1d1ac4b23add4f574deaf2d3ed85e3756"),
    ("SixTransport", 18, "2b33c31e5d6f3340cdc1318417050c21b808b94f2ea87b91dc13cb2ce62575d0"),
    ("SixPolicy", 20, "9a523cd034d6655ee0d07efecacd986951046613b119c2cb54675d924761276c"),
    ("SixFrontier", 36, "49e0725abdd256d3dc19534c2a4ec9c9afc4decabc5fd20577b9760645ce0a57"),
]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$")


def snapshot(name, digest):
    data = (ROOT / name).read_bytes().replace(b"\r\n", b"\n")
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Source differs from the recorded snapshot: {name}")
    return data


def expected(raw, count):
    body = raw.decode("utf8")
    if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", body):
        raise ValueError("Unchecked placeholder or native proof found")
    decl = re.findall(r"^theorem (\w+)\b", body, flags=re.MULTILINE)
    if len(decl) != count or len(set(decl)) != count:
        raise ValueError(f"Expected {count} unique theorem declarations")
    return {"SixGame." + name for name in decl}


def audit(output, wanted):
    seen = set()
    for line in output.splitlines():
        if not line.strip():
            continue
        match = REPORT.fullmatch(line)
        if not match:
            raise RuntimeError(f"Unexpected compiler output: {line}")
        name, axioms = match.groups()
        if name not in wanted or name in seen:
            raise RuntimeError(f"Unexpected or duplicate declaration: {name}")
        seen.add(name)
        extra = {a.strip() for a in (axioms or "").split(",") if a.strip()} - AXIOMS
        if extra:
            raise RuntimeError(f"Unexpected axioms in {name}: {extra}")
    if seen != wanted:
        raise RuntimeError(f"Missing axiom reports: {wanted - seen}")


def verify(args):
    paths = (args.mathlib_path.read_text(encoding="utf-8-sig").strip()
             if args.mathlib_path else os.environ.get("LEAN_PATH", ""))
    roots = [str(Path(p).resolve()) for p in paths.split(os.pathsep) if p]
    if not roots:
        raise ValueError("Supply --mathlib-path or set LEAN_PATH to compiled Mathlib")
    log, names = [], set()

    def record(text):
        if text:
            print(text, flush=True)
            log.append(text)

    with tempfile.TemporaryDirectory(prefix="six-position-") as temp:
        dest = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([temp, *roots]))

        def run(name, *options):
            if args.lean_bin and name in {"lean", "leanchecker"}:
                exe = str(args.lean_bin.resolve() / name)
            else:
                exe = name
            proc = subprocess.run([exe, *options], cwd=temp, env=env, timeout=900,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  encoding="utf8")
            out = proc.stdout.strip()
            if proc.returncode or "warning:" in out or "sorry" in out:
                raise RuntimeError(f"{name} ({proc.returncode}):\n{out}")
            return out

        version = run("lean", "--version")
        if "version 4.36.0," not in version:
            raise RuntimeError(f"Expected Lean 4.36.0, got {version}")
        record(version)
        generator = "generate.py"
        (dest / generator).write_bytes(snapshot(generator, GENERATOR))
        run(sys.executable, "-I", "-S", "-B", "-X", "utf8", generator)
        record(f"{generator} sha256_lf={GENERATOR}")
        for module, count, digest in MODULES:
            name = module + ".lean"
            source = snapshot(name, digest)
            wanted = expected(source, count)
            if names & wanted:
                raise ValueError("Duplicate fully qualified theorem name")
            names.update(wanted)
            if module == "SixData":
                if (dest / name).read_bytes() != source:
                    raise ValueError("The generated Lean certificate file changed")
                record("PASS regenerated SixData.lean")
            else:
                (dest / name).write_bytes(source)
            record(f"{name} sha256_lf={digest}")
            compiled = run("lean", "-j", "2", "-o", module + ".olean", name)
            audit(compiled, wanted)
            record(compiled)
            replay = run("leanchecker", "--verbose", module)
            if f"replaying {module}" not in replay.splitlines():
                raise RuntimeError(f"Missing kernel replay marker for {module}")
            record(f"replaying {module}")
            record(f"PASS {module} theorems={count}")
        snapshot(generator, GENERATOR)
        for module, _, digest in MODULES:
            snapshot(module + ".lean", digest)
        record(f"PASS modules={len(MODULES)} unique_theorems={len(names)} axiom_reports={len(names)}")
    if args.log:
        args.log.write_bytes(("\n".join(log) + "\n").encode("utf8"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, help="directory containing lean and leanchecker")
    parser.add_argument("--mathlib-path", type=Path, help="file listing LEAN_PATH to compiled Mathlib")
    parser.add_argument("--log", type=Path, help="save successful verification to this path")
    verify(parser.parse_args())
