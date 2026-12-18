"""Fingerprint local code and protocol before the first run. Standard library only."""
from hashlib import sha256
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FILES = ("confirm/PROTOCOL.md","confirm/inputs.py","confirm/lock.py","confirm/experiment.py",
         "fresh/source.py","quac/run.py","decision/retrieve.py","passage/preserve.py")


def fingerprint():
    return {f:sha256((ROOT/f).read_bytes().replace(b"\r\n",b"\n")).hexdigest() for f in FILES}


def require():
    p = HERE/"lock.json"
    saved = json.loads(p.read_bytes())
    if saved!=fingerprint():
        raise RuntimeError("Fresh protocol or implementation no longer matches frozen bytes")
    return sha256(p.read_bytes().replace(b"\r\n",b"\n")).hexdigest()


if __name__=="__main__":
    if sys.argv[1:]==["--freeze"]:
        with (HERE/"lock.json").open("xb") as f:
            f.write((json.dumps(fingerprint(),indent=2)+"\n").encode())
    print("PASS",require())
