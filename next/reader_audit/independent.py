"""Read-only corpus layout, record integrity and character positions."""
from hashlib import sha256
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
READER = ROOT/"reader"
CACHE = READER/".cache"
TAGS = ("quac","coqa")
METHODS = ("O.D","X.D","X.I","F")
DATA = dict(quac=("quac/.cache/val_v0.2.json",
                  "09e622916280ba04c9352acb1bc5bbe80f11a2598f6f34e934c51d9e6570f378"),
            coqa=("coqa/.cache/coqa-dev-v1.0.json",
                  "dfa367a9733ce53222918d0231d9b3bedc2b8ee831a2845f62dfc70701f2540a"))
CUT = re.compile(r"""[.!?]["')\]}’”]*(?=\s+)""")
TOKEN = re.compile("[a-z0-9]+")


def digest(path,lf=False):
    raw = path.read_bytes()
    if lf:
        raw = raw.replace(b"\r\n",b"\n")
    return sha256(raw).hexdigest()


def completed():
    # Refuse even the first real evaluation until the two complete predictions
    # and the frozen main results are present and agree with their manifests.
    assert __debug__
    result = json.loads((READER/"results.json").read_bytes())
    manifest = json.loads((CACHE/"reading.json").read_bytes())
    assert result==dict(manifest,results=result["results"])
    assert json.loads((CACHE/"choices.json").read_bytes())=={
        k:manifest[k] for k in ("selection","lock_sha256")}
    lock = READER/"lock.json"
    assert digest(lock,True)==manifest["lock_sha256"]
    frozen = json.loads(lock.read_bytes())
    assert frozen["spectra"]=={"quac":4935,"coqa":2588}
    assert frozen["model"]=="adc3b06f79f797d1c575d5479d6f5efe54a9e3b4"
    for path,expected in frozen["files"].items():
        assert digest(ROOT/path,True)==expected
    for tag in TAGS:
        assert result["answers"][tag]["nonfirst"]==result["selection"][tag]["nonfirst"]
        for file,k in (("picks","selection"),("answers","answers")):
            assert digest(CACHE/f"{tag}.{file}.jsonl")==result[k][tag]["sha256"]
    return result


def bounds(body):
    ends = [m.end() for m in CUT.finditer(body)]+[len(body)]
    left = 0
    for right in ends:
        while left<right and body[left].isspace():
            left += 1
        if left<right:
            yield left,left+len(body[left:right].rstrip())
        left = right


class Index:
    def __init__(self,items):
        # items are (title, section, body, questions, object)
        corpus = {}
        for title,section,text,_,_ in sorted(items,key=lambda r:r[:3],reverse=True):
            corpus[text] = (title,section)
        docs = sorted(corpus,key=lambda s:(corpus[s],s))
        self.spans,self.doc,self.cost = [],{},[]
        for body in docs:
            first = len(self.spans)
            for lo,hi in bounds(body):
                self.spans.append((body,lo,hi))
                self.cost.append(len(TOKEN.findall(body[lo:hi].lower())))
            self.doc[body] = range(first,len(self.spans))
            assert self.doc[body]
        self.items = items

    def parts(self,mask):
        assert type(mask) is list and len(mask)<=10 and mask==sorted(set(mask))
        assert all(type(z) is int and 0<=z<len(self.spans) for z in mask)
        runs = []
        for index,z in enumerate(mask):
            body,lo,hi = self.spans[z]
            if index and mask[index-1]==z-1 and runs[-1][0]==body:
                runs[-1] = (body,runs[-1][1],hi)
            else:
                runs.append((body,lo,hi))
        return [body[lo:hi] for body,lo,hi in runs]

    def expected_keys(self):
        for d,item in enumerate(self.items):
            for t in range(1,len(item[3])):
                yield d,t


def build(tag):
    source,expected = DATA[tag]
    raw = (ROOT/source).read_bytes()
    assert sha256(raw).hexdigest()==expected
    data = json.loads(raw)["data"]
    if tag=="quac":
        items = [(a["title"],a["section_title"],p["context"].rstrip().removesuffix("CANNOTANSWER").rstrip(),
                  [qa["question"] for qa in p["qas"]],p["qas"]) for a in data for p in a["paragraphs"]]
    else:
        items = [("","",x["story"],[q["input_text"] for q in x["questions"]],x) for x in data]
    return Index(items)


def lines(tag,index):
    with (CACHE/f"{tag}.picks.jsonl").open("rb") as p,(CACHE/f"{tag}.answers.jsonl").open("rb") as a:
        for key,left,right in zip(index.expected_keys(),p,a,strict=True):
            d,t,masks = json.loads(left)
            i,j,preds = json.loads(right)
            assert all(type(x) is int for x in (d,t,i,j))
            assert key==(d,t)==(i,j) and len(masks)==len(preds)==4
            for mask in masks:
                index.parts(mask)
            assert len(masks[-1])==10
            fees = [sum(index.cost[s] for s in mask) for mask in masks]
            assert max(fees)==fees[-1]
            yield d,t,masks,preds,fees
