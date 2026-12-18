"""Offline, single-root check. Each module is compiled and replayed once.

Pass --mathlib-path with a file whose contents give the local Mathlib search
path to include concrete real instantiations. No local .olean is used.
"""
from argparse import ArgumentParser
from pathlib import Path
import subprocess
from graphlib import TopologicalSorter
from hashlib import sha256
import os
import shutil
import re
import tempfile

ROOT=Path(__file__).resolve().parent
ALLOW={"propext","Classical.choice","Quot.sound"}


def check(bin_dir=None,mathlib_path=None,log=None,only=None):
    sources={}
    deps={}
    real=set()
    count={}
    for src in sorted([*ROOT.glob("*.lean"),*ROOT.glob("*/*.lean")]):
        name=src.stem
        text=src.read_text("utf8")
        if name in sources:
            raise ValueError("ambiguous module "+name)
        sources[name]=src
        imps=re.findall(r"^import\s+([a-zA-Z0-9_.]+)\s*$",text,re.M)
        if any(k.startswith("Mathlib.") for k in imps):
            real.add(name)
        deps[name]={k for k in imps if k!="Std" and not k.startswith("Mathlib.")}
        count[name]=len(re.findall(r"^#print axioms ",text,re.M))
    order=list(TopologicalSorter(deps).static_order())
    if set(order)!=set(sources):
        raise ValueError(f"unknown imports {set(order)-sources.keys()}")
    if only:
        want={m for m,p in sources.items() if p.parent.name in only}
        for m in reversed(order):
            if m in want:
                want.update(deps[m])
        order=[m for m in order if m in want]
    order=[m for m in order if m not in real]+([m for m in order if m in real] if mathlib_path else [])
    records=[]
    def show(s):
        records.append(s)
        print(s,flush=True)
    with tempfile.TemporaryDirectory(prefix="affine-proof-replay-") as tmp:
        def invoke(bin,*args,math=False):
            extra=mathlib_path.read_text("utf-8-sig").strip() if math and mathlib_path else ""
            env=dict(os.environ,LEAN_PATH=tmp+(os.pathsep+extra if extra else ""))
            executable=str(bin_dir.resolve()/bin) if bin_dir else bin
            p=subprocess.run([executable,*args],cwd=tmp,env=env,stdout=subprocess.PIPE,
                 stderr=subprocess.STDOUT,timeout=360,encoding="utf8")
            if p.returncode:
                raise RuntimeError((bin,args,p.stdout))
            return p.stdout.strip()
        show(invoke("lean","--version"))
        for name in order:
            src=sources[name]
            if deps[name]&real and name not in real:
                raise ValueError("unmarked real dependency "+name)
            shutil.copyfile(src,Path(tmp)/src.name)
            digest=sha256(src.read_bytes()).hexdigest()
            show(f"{src.relative_to(ROOT).as_posix()} sha256={digest}")
            out=invoke("lean","-j","2","-o",f"{name}.olean",src.name,math=name in real)
            if re.search(r"warning:|sorry|error:|admit",out):
                raise ValueError((name,out))
            lines=[s for s in out.splitlines() if "depends on axioms:" in s or "does not depend on any axioms" in s]
            if len(lines)!=count[name]:
                raise ValueError((name,"unexpected axiom count",out))
            for line in lines:
                show(line)
                if "depends on axioms:" in line:
                    items={s.strip() for s in line.split("depends on axioms:",1)[1].strip(" []").split(",")}
                    if items-ALLOW:
                        raise ValueError((name,"unapproved axioms",items))
            checked=invoke("leanchecker","--verbose",name,math=name in real)
            if f"replaying {name}" not in checked or re.search(r"error:|warning:",checked):
                raise ValueError((name,checked))
            show("kernel replay passed "+name)
        show(f"PASS unique_modules={len(order)} reports={sum(count[m] for m in order)} real_modules={len(set(order)&real)}")
    if log:
        log.parent.mkdir(parents=True,exist_ok=True)
        log.write_bytes(("\n".join(records)+"\n").encode())


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--mathlib-path",type=Path)
    p.add_argument("--only",nargs="+")
    p.add_argument("--log",type=Path)
    a=p.parse_args()
    check(a.lean_bin,a.mathlib_path,a.log,a.only)
