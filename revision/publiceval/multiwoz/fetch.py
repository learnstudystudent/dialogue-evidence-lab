"""Acquire only pinned official raw data, its README, and the repository license."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1, sha256
from pathlib import Path
from urllib.request import urlopen
from time import sleep
import json

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "data" / "multiwoz"
HERE = Path(__file__).resolve().parent
REV = "fe0c8e65cfcd8462bd33c86e35f21addc84ca82b"
PREFIX = "data/MultiWOZ_2.2/"
RAW = f"https://raw.githubusercontent.com/budzianowski/multiwoz/{REV}/"
TREE = f"https://api.github.com/repos/budzianowski/multiwoz/git/trees/{REV}?recursive=1"
COUNTS = {"train": 17, "dev": 2, "test": 2}


def fetch(url):
    for i in range(4):
        try:
            with urlopen(url, timeout=65) as r:
                return r.read()
        except OSError:
            if i == 3:
                raise
            sleep(2**i)


def commit(path, data):
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError("existing file differs " + str(path))
    else:
        path.parent.mkdir(exist_ok=True, parents=True)
        with path.open("xb") as f:
            f.write(data)
    return sha256(data).hexdigest()


def main():
    desired = [f"{s}/dialogues_{i:03}.json" for s, n in COUNTS.items() for i in range(1, n+1)]
    desired.extend(["README.md", "LICENSE"])
    known = HERE / "archives.json"
    if known.exists():
        refs = json.loads(known.read_bytes())["files"]
    else:
        tree = json.loads(fetch(TREE))
        if tree["truncated"] or tree["sha"] != REV:
            raise RuntimeError("invalid git tree")
        lookup = {item["path"]: item for item in tree["tree"]}
        refs = {n:lookup[n if n == "LICENSE" else PREFIX+n] for n in desired}

    def one(n):
        ref = refs[n]
        f = DATA / n
        path = n if n == "LICENSE" else PREFIX+n
        if ref["path"] != path:
            raise ValueError("path mismatch")
        raw = f.read_bytes() if f.exists() else fetch(RAW+path)
        stamp = f"blob {len(raw)}\0".encode()
        if len(raw) != ref["size"] or sha1(stamp+raw).hexdigest() != ref["sha"]:
            raise ValueError("unexpected blob " + n)
        digest = commit(f, raw)
        print("VERIFIED", n, len(raw), digest[:12], flush=True)
        return dict(path=path, size=len(raw), sha=ref["sha"], sha256=digest)

    with ThreadPoolExecutor(max_workers=4) as pool:
        result = dict(zip(desired, pool.map(one, desired)))
    record = dict(rev=REV, repo="budzianowski/multiwoz", raw=RAW, files=result)
    print("MANIFEST", commit(known, (json.dumps(record, indent=2)+"\n").encode()), flush=True)


if __name__ == "__main__":
    main()
