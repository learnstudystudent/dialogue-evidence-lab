"""Verify the three working trees and optional historical archives. Python 3.10+."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path, PurePosixPath
from zipfile import ZipFile
import json
import re

ROOT = Path(__file__).resolve().parent


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read_manifest(raw, entry):
    name = entry["manifest"]
    require(sha256(raw).hexdigest() == entry["manifest_hash"], f"Manifest differs: {name}")
    files = {}
    for line in raw.decode("utf8").splitlines():
        digest, local = line.split("  ", 1)
        p = PurePosixPath(local)
        require(re.fullmatch("[0-9a-f]{64}", digest), f"Invalid digest for {local}")
        require(local == p.as_posix() and not p.is_absolute() and ".." not in p.parts
                and "\\" not in local and ":" not in local and local not in files,
                f"Invalid path: {local}")
        files[local] = digest
    require(len(files) + 1 == entry["files"], "Unexpected number of files")
    return files


def digest_file(path):
    h = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_tree(entry):
    base = ROOT / entry["dir"]
    mf = base / PurePosixPath(entry["manifest"]).name
    require(mf.resolve().is_relative_to(ROOT), f"Unexpected location: {mf}")
    files = read_manifest(mf.read_bytes(), entry)
    for n, h in files.items():
        q = base / n
        require(q.resolve().is_relative_to(base) and digest_file(q) == h, f"Changed: {q}")
    print(f"PASS {base.name} ({len(files)} files + manifest)")


def verify_archive(folder, entry):
    path = folder / entry["file"]
    require(path.resolve().is_relative_to(folder), "Unexpected archive path")
    require(path.stat().st_size == entry["bytes"] and digest_file(path) == entry["sha256"],
            f"Archive differs: {path}")
    with ZipFile(path) as archive:
        mf = entry["manifest"]
        files = read_manifest(archive.read(mf), entry)
        members = {str(PurePosixPath(mf).parent / n): h for n, h in files.items()}
        require(sorted(archive.namelist()) == sorted([mf, *members]), f"Inventory differs: {path}")
        for name, expected in members.items():
            require(sha256(archive.read(name)).hexdigest() == expected, f"{path.name}: {name}")
    print(f"PASS {path.name} ({entry['files']} entries)")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path, help="also check all five release ZIPs in this folder")
    args = parser.parse_args()
    records = json.loads((ROOT / "snapshots.json").read_text("utf8"))
    tree_names = [i["dir"] for i in records if i["dir"]]
    require(sorted(tree_names) == ["frontiers", "next", "revision"]
            and len(set(i["file"] for i in records)) == len(records) == 5, "Incomplete index")
    for entry in records:
        if entry["dir"]:
            verify_tree(entry)
        if args.archives:
            verify_archive(args.archives.resolve(), entry)
    print("All requested checks passed. No data or models downloaded.")


if __name__ == "__main__":
    main()
