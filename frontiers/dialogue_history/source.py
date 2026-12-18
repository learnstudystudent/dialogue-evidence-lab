"""MultiDoc2Dial v1.0. Return the raw validation and document JSON objects.

Use Python 3.10+ and only its standard library. This loader never imports a
dataset script and never decompresses a training or test member.
"""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile
import argparse
import json

CACHE = Path(__file__).resolve().parent / ".cache"
URL = "https://doc2dial.github.io/multidoc2dial/file/multidoc2dial.zip"
ARCHIVE = (6868509, "f0c034c249663d7b3cb08b19cf2cc2c3d101372485be982621d4711931a1ce00")
MEMBERS = (
    ("multidoc2dial_dial_validation.json", 6940151,
     "ce063938b53d96f6128275d76c0ba967a435e3d865d011aaeb6461c2538b2ce4"),
    ("multidoc2dial_doc.json", 46216321,
     "7205be05b7c260fd3c0eda4d98a4abddf7af66c364238f1be509aa139414012d"),
)


def _check(name, raw, size, digest):
    if len(raw) != size or sha256(raw).hexdigest() != digest:
        raise ValueError(f"unexpected size or SHA-256 for {name}")


def _fetch(missing):
    with urlopen(URL, timeout=60) as response:
        raw = response.read(ARCHIVE[0] + 1)
    _check("official archive", raw, *ARCHIVE)
    with ZipFile(BytesIO(raw)) as archive:
        for name, size, digest in missing:
            member = archive.getinfo("multidoc2dial/" + name)
            if member.file_size != size:
                raise ValueError(f"unexpected member size for {name}")
            data = archive.read(member)
            _check(name, data, size, digest)
            CACHE.mkdir(exist_ok=True)
            (CACHE / name).write_bytes(data)


def load(offline=True):
    """Return (dialogue_json, document_json), exactly as json.loads reads them."""
    missing = [entry for entry in MEMBERS if not (CACHE / entry[0]).is_file()]
    if missing:
        if offline:
            raise FileNotFoundError(f"missing {missing[0][0]}. Run python -B source.py --fetch")
        _fetch(missing)
    objects = []
    for name, size, digest in MEMBERS:
        raw = (CACHE / name).read_bytes()
        _check(name, raw, size, digest)
        value = json.loads(raw)
        if not isinstance(value, dict):
            raise TypeError(f"expected a JSON object in {name}")
        objects.append(value)
    return objects[0], objects[1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="download the archive only if a member is missing")
    args = parser.parse_args()
    dialogue, document = load(offline=not args.fetch)
    print("PASS MultiDoc2Dial v1.0",
          sum(len(v) for v in dialogue["dial_data"].values()), "validation dialogues,",
          sum(len(v) for v in document["doc_data"].values()), "documents")
