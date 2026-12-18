"""Create or verify the portable public research snapshot. Standard library only."""
from __future__ import annotations
from hashlib import sha256
from pathlib import Path
from tempfile import NamedTemporaryFile, TemporaryDirectory
import argparse
import json
import os
import re
import subprocess
import sys
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED


ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT/"MANIFEST.sha256"
ALLOW = {".md",".py",".lean",".json",".csv",".txt",".pdf",".html",".tex"}
OMIT = {".cache","tmp","__pycache__",".pytest_cache",".git",".venv",".mypy_cache"}
STAMP = (2026,12,16,0,0,0)


def collect():
    files = {}
    for base,dirs,names in os.walk(ROOT):
        parent = Path(base)
        dirs[:] = sorted(name for name in dirs if name not in OMIT and not name.startswith(".")
                         and not (parent/name).is_symlink())
        for name in sorted(names):
            candidate = parent/name
            if candidate == MANIFEST:
                continue
            if name!=".gitignore" and (candidate.suffix not in ALLOW or name.startswith(".")):
                continue
            if (candidate.is_symlink() or not candidate.is_file()
                    or not candidate.resolve().is_relative_to(ROOT)):
                raise ValueError("outside release path: "+str(candidate))
            key = candidate.relative_to(ROOT).as_posix()
            if candidate.suffix==".pdf" and key!="output/pdf/evidence-under-budget.pdf":
                raise ValueError("unexpected PDF: "+key)
            files[key] = candidate
    for key in ("README.md","index.html","output/pdf/evidence-under-budget.pdf",
                "paper/evidence-under-budget.tex","select_evidence.py","mixed/BOUNDARY.md",
                "wide/solve.py","passage/preserve.py","verify.py","release.py"):
        if key not in files:
            raise ValueError("incomplete release: "+key)
    return dict(sorted(files.items()))


def content(files):
    return "".join(f"{sha256(p.read_bytes()).hexdigest()}  {k}\n" for k,p in files.items()).encode()


def inspect(files):
    for name,path in files.items():
        if path.suffix==".py":
            compile(path.read_bytes(),name,"exec")
        if path.suffix==".json":
            json.loads(path.read_bytes())
        if path.suffix==".md":
            for item in re.findall(r"\]\(([^)\n]+)\)",path.read_text("utf8")):
                link = item.split("#")[0].strip()
                if not link or link.startswith(("https://","http://","mailto:")):
                    continue
                q = (path.parent/link).resolve()
                if q==MANIFEST:
                    continue
                if q.is_dir():
                    q = q/"README.md"
                if not q.is_relative_to(ROOT) or q.relative_to(ROOT).as_posix() not in files:
                    raise ValueError(f"unresolvable Markdown link: {name}: {item}")
    print("PASS release inventory, Python sources, local Markdown links and JSON",len(files),flush=True)


def verify(files):
    if not MANIFEST.is_file() or MANIFEST.read_bytes()!=content(files):
        raise ValueError("release manifest differs from these files")
    print("PASS SHA-256 manifest",len(files),"files plus manifest",flush=True)


def archive(files,target):
    files = dict(files)
    files[MANIFEST.name] = MANIFEST
    target.parent.mkdir(parents=True,exist_ok=True)
    with NamedTemporaryFile(prefix=".evidence-",dir=target.parent,suffix=".zip",delete=False) as f:
        temp = Path(f.name)
    try:
        with ZipFile(temp,"w",compression=ZIP_DEFLATED,compresslevel=9) as z:
            for key,path in sorted(files.items()):
                meta = ZipInfo("next/"+key,STAMP)
                meta.create_system = 3
                meta.external_attr = 0o100644 << 16
                z.writestr(meta,path.read_bytes(),compress_type=ZIP_DEFLATED,compresslevel=9)
        with ZipFile(temp) as z:
            if z.testzip() is not None or len(z.namelist())!=len(files):
                raise ValueError("invalid compressed copy")
            if any(z.read("next/"+k)!=v.read_bytes() for k,v in files.items()):
                raise ValueError("compressed copy does not match source")
        # Only the named release is replaced. The old frontier release is separate.
        os.replace(temp,target)
    finally:
        if temp.is_file():
            temp.unlink()
    print("PASS",target,target.stat().st_size,sha256(target.read_bytes()).hexdigest(),flush=True)


def check_copy(target,full):
    with TemporaryDirectory(prefix="nlp-release-") as folder:
        base = Path(folder)
        with ZipFile(target) as z:
            # Extract only this just-verified snapshot, using its known names.
            for k,path in dict(collect(),**{MANIFEST.name:MANIFEST}).items():
                body = z.read("next/"+k)
                if body!=path.read_bytes():
                    raise ValueError("release copy mismatch: "+k)
                out = base/"next"/k
                out.parent.mkdir(parents=True,exist_ok=True)
                out.write_bytes(body)
        env = dict(os.environ,NUMBA_CACHE_DIR=str(base/"jit"),HF_HUB_OFFLINE="1",
                   TRANSFORMERS_OFFLINE="1")
        run = [sys.executable,"-I","-S","-B","-X","utf8"]
        subprocess.run(run+["next/release.py"],cwd=base,check=True,env=env)
        subprocess.run(run+["next/verify_all.py"],cwd=base,check=True,env=env)
        if full:
            subprocess.run([sys.executable,"-B","-X","utf8","next/verify_all.py","--tests"],
                           cwd=base,check=True,env=env)
        subprocess.run(run+["next/release.py"],cwd=base,check=True,env=env)
        if any(p.is_dir() and p.name==".cache" for p in (base/"next").rglob("*")):
            raise ValueError("clean tests should not create model caches")
        print("PASS isolated archive tests",flush=True)


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build",action="store_true",help="recreate the separate snapshot and manifest")
    p.add_argument("--copy-test",action="store_true",help="also test a temporary extracted archive")
    p.add_argument("--full",action="store_true",help="add dependencies-based checks in the extracted copy")
    args = p.parse_args()
    if args.full and not args.copy_test:
        p.error("--full requires --copy-test")
    files = collect()
    inspect(files)
    outfile = ROOT.parent/"dist"/"nlp-evidence-20261216.zip"
    if args.build:
        MANIFEST.write_bytes(content(files))
    verify(files)
    if args.build:
        archive(files,outfile)
    if args.copy_test:
        check_copy(outfile,args.full)
