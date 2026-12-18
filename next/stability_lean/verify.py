"""Compile PathStability.lean, inspect theorem dependencies and replay the kernel."""
from __future__ import annotations
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parent
MODULE="PathStability"
NAMESPACE="PathStability"
SOURCE_HASH="98c8ef25e270a46ec41c106d6f82aab6bcc07105b8304644b01df0d7c6c18476"
N_THEOREMS=47
PERMITTED={"propext","Classical.choice","Quot.sound"}
TRACE=re.compile(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$")


def source():
    text=(ROOT/(MODULE+".lean")).read_bytes().replace(b"\r\n",b"\n")
    if sha256(text).hexdigest()!=SOURCE_HASH:
        raise ValueError("Source hash mismatch")
    code=text.decode("utf8")
    if re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b",code):
        raise ValueError("Unverified declaration or unchecked evaluation")
    decl=re.findall(r"^theorem (\w+)\b",code,re.MULTILINE)
    if len(decl)!=N_THEOREMS or len(set(decl))!=N_THEOREMS:
        raise ValueError("Changed theorem list")
    return text,{NAMESPACE+"."+k for k in decl}


def reports(stdout,expected):
    names=set()
    for line in stdout.splitlines():
        m=TRACE.fullmatch(line)
        if not m:
            raise RuntimeError("Unknown compiler report: "+line)
        name,items=m.groups()
        if name in names or name not in expected:
            raise RuntimeError("Unexpected theorem: "+name)
        names.add(name)
        extra={x.strip() for x in (items or "").split(",") if x.strip()}-PERMITTED
        if extra:
            raise RuntimeError(f"Nonstandard assumptions in {name}: {extra}")
    if names!=expected:
        raise RuntimeError("Missing theorem reports")


def verify(options):
    paths=options.mathlib_path.read_text(encoding="utf-8-sig").strip() if options.mathlib_path else os.environ.get("LEAN_PATH","")
    roots=[str(Path(k).resolve()) for k in paths.split(os.pathsep) if k]
    if not roots:
        raise ValueError("Provide --mathlib-path or LEAN_PATH pointing at compiled Mathlib")
    payload,expected=source()
    cache=ROOT/".cache"
    cache.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="replay-",dir=cache) as path:
        env=dict(os.environ,LEAN_NUM_THREADS="2",LEAN_PATH=os.pathsep.join([str(path),*roots]))
        folder=Path(path)
        (folder/(MODULE+".lean")).write_bytes(payload)
        def run(program,*args):
            exe=str(options.lean_bin.resolve()/program) if options.lean_bin else program
            job=subprocess.run([exe,*args],cwd=folder,env=env,timeout=900,encoding="utf8",
                               stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            s=job.stdout.strip()
            if job.returncode or "warning:" in s or "sorry" in s or "error:" in s:
                raise RuntimeError(f"{program} failed ({job.returncode})\n{s}")
            return s
        version=run("lean","--version")
        if "version 4.36.0," not in version:
            raise ValueError("Expected Lean 4.36.0, got "+version)
        compiler=run("lean","-j","2","-o",MODULE+".olean",MODULE+".lean")
        reports(compiler,expected)
        replay=run("leanchecker","--verbose",MODULE)
        marker="replaying "+MODULE
        if marker not in replay.splitlines():
            raise ValueError("Kernel replay acknowledgement missing")
        if source()!=(payload,expected):
            raise ValueError("Source changed during compilation")
    lines=[version,f"{MODULE}.lean sha256_lf={SOURCE_HASH}",compiler,marker,
           f"PASS {MODULE} theorems={len(expected)}",
           f"PASS modules=1 unique_theorems={len(expected)} axiom_reports={len(expected)}"]
    report="\n".join(lines)+"\n"
    if options.log:
        options.log.write_bytes(report.encode())
    print(report,end="")


if __name__=="__main__":
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--lean-bin",type=Path)
    arg.add_argument("--mathlib-path",type=Path)
    arg.add_argument("--log",type=Path)
    verify(arg.parse_args())
