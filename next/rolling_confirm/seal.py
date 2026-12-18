"""Hash the prospective replay and its original fixed-catalogue dependencies."""
from hashlib import sha256
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FILES = ("rolling_confirm/PROTOCOL.md","rolling_confirm/seal.py","rolling_confirm/replay.py",
         "confirm/lock.json","confirm/results.json","confirm/audit.py")


def current():
    original = json.loads((ROOT/"confirm/lock.json").read_bytes())
    assert original == {f:digest(ROOT/f) for f in original}
    return {f:digest(ROOT/f) for f in FILES}


def digest(path):
    return sha256(path.read_bytes().replace(b"\r\n",b"\n")).hexdigest()


def require():
    source = HERE/"seal.json"
    if json.loads(source.read_bytes())!=current():
        raise ValueError("Reconstruction files differ from the pre-run seal")
    return digest(source)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    if sys.argv[1:]==["--freeze"]:
        with (HERE/"seal.json").open("xb") as out:
            out.write((json.dumps(current(),indent=2)+"\n").encode())
    print("PASS",require())
