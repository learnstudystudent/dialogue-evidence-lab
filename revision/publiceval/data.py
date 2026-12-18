"""Pinned, unmodified CrossWOZ archives. No extraction of arbitrary ZIP paths."""
from dataclasses import dataclass
from pathlib import Path
from zipfile import ZipFile
from hashlib import sha256
import json

ROOT=Path(__file__).resolve().parents[1]
ARCH=ROOT/"data"/"crosswoz"
REV="df82c9fdff91b9b130f2d6b89110d3870ba6260e"
SRC=f"https://raw.githubusercontent.com/thu-coai/CrossWOZ/{REV}/"
SUMS={
    "train":"b81f6a0845011bb4593d21dd58e2d76af4dd5d52e300ecc68cb8dee17ccc3cf8",
    "val":"b2b717990f6f0a1c98daaf5dc465e61d42f7de69c0d31e88e674275b1f34c94c",
    "test":"e57703894995211bba8638f130dc7df81e8992b71f3c05c10022ad23d6ca5310",
}
SIZE={"train":(5012,42346),"val":(500,4229),"test":(500,4238)}
LICENSE="c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4"


def fetch():
    from urllib.request import urlopen, Request
    ARCH.mkdir(exist_ok=True,parents=True)
    for name,sha in [("LICENSE",LICENSE)]+[("data/crosswoz/"+s+".json.zip",h) for s,h in SUMS.items()]:
        dest=ARCH/Path(name).name
        if not dest.exists():
            raw=urlopen(Request(SRC+name,headers={"User-Agent":"nlp-local-research"}),timeout=90).read()
            if sha256(raw).hexdigest()!=sha:
                raise ValueError("unexpected bytes")
            with dest.open("xb") as f:
                f.write(raw)
        if sha256(dest.read_bytes()).hexdigest()!=sha:
            raise ValueError(f"unexpected file: {dest}")
        print("OK",dest.name,sha)


@dataclass(frozen=True)
class Turn:
    dialogue_id:str
    turn:int
    prev:str
    text:str
    slots:tuple[str,...]|None


def turns(split, *, labels=False):
    f=ARCH/(split+".json.zip")
    if sha256(f.read_bytes()).hexdigest()!=SUMS[split]:
        raise ValueError("original file mismatch")
    with ZipFile(f) as z:
        data=json.loads(z.read(split+".json"))
    rows=[]
    for key,session in data.items():
        prev=""
        for i,m in enumerate(session["messages"]):
            if m["role"]=="usr":
                slots=None
                if labels:
                    slots=tuple(sorted({z[2] for z in m["dialog_act"] if z[0]=="Request"}))
                rows.append(Turn(key,i,prev,m["content"],slots))
                prev=""
            elif m["role"]=="sys":
                prev=m["content"]
            else:
                raise ValueError("unknown speaker")
    if (len(data),len(rows))!=SIZE[split]:
        raise ValueError("data changed")
    return rows


if __name__=="__main__":
    fetch()
