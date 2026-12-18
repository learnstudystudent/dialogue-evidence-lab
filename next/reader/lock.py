"""Local design and program snapshot. This is not third-party registration."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
LOCK=HERE/"lock.json"
SOURCES=[
    "reader/PROTOCOL.md","reader/lock.py","reader/reader_core.py","reader/reader_model.py",
    "reader/compare.py","fusion_transfer/PROTOCOL.md","fusion_transfer/run_transfer.py",
    "fusion_transfer/quac.json","fusion_transfer/coqa.json","fusion/features.py",
    "fusion/fusion_data.py","cross_corpus/transfer.py","quac/run.py","use/trees.py",
    "decision/fit.py","decision/evaluate.py","decision/packing.py","decision/retrieve.py",
    "dense/encoder.py","dense/fetch.py",
]


def norm(p):
    return p.read_bytes().replace(b"\r\n",b"\n")


def value():
    return dict(files={s:sha256(norm(ROOT/s)).hexdigest() for s in SOURCES},
        spectra={"quac":4935,"coqa":2588},model="adc3b06f79f797d1c575d5479d6f5efe54a9e3b4")


def verify():
    body=norm(LOCK)
    if json.loads(body)!=value():
        raise RuntimeError("reader protocol or a source file changed")
    return sha256(body).hexdigest()


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--initial",action="store_true")
    args=parser.parse_args()
    if args.initial:
        if LOCK.exists() or (HERE/"results.json").exists() or any(
                (HERE/".cache").glob("*.json*")):
            raise FileExistsError("files already exist, refusing to recreate the seal")
        with LOCK.open("xb") as f:
            f.write((json.dumps(value(),indent=2)+"\n").encode())
    print("reader",verify())
