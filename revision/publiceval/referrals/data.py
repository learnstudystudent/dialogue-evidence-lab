"""Feature-only turn prefixes, with a separate train-only target extraction path."""
from dataclasses import dataclass
from collections import Counter
from pathlib import Path
from hashlib import sha256
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DATA = ROOT / "data" / "multiwoz"
OUT = ROOT / "experiments" / "referrals"
MANIFEST = HERE.parent / "multiwoz" / "archives.json"
MANIFEST_SHA = "4284dced663173320aaafb1fc762ba7e85ae567132743459fc89fa21c1e748f5"
SLOTS = ("taxi-departure", "taxi-destination", "taxi-arriveby", "taxi-leaveat")
NFILES = {"train": 17, "dev": 2, "test": 2}
EXPECTED = {"train": (8437, 56776), "dev": (1000, 7374), "test": (1000, 7372)}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(split, index):
    if digest(MANIFEST) != MANIFEST_SHA:
        raise ValueError("source manifest changed")
    name = f"{split}/dialogues_{index:03}.json"
    blob = (DATA / name).read_bytes()
    if sha256(blob).hexdigest() != json.loads(MANIFEST.read_bytes())["files"][name]["sha256"]:
        raise ValueError("changed source "+name)
    return blob


@dataclass(frozen=True)
class Prefix:
    key: str
    index: int
    current: str
    history: tuple[str, ...]


def project(raw):
    """Only decode dialogue_id, speaker and utterance from pinned data layout."""
    d = role = None
    history = []
    for line in raw.splitlines():
        if line.startswith(b'    "dialogue_id":'):
            d = json.loads(line.split(b":",1)[1].rstrip(b" ,"))
            history = []
        elif line.startswith(b'        "speaker":'):
            role = json.loads(line.split(b":",1)[1].rstrip(b" ,"))
        elif line.startswith(b'        "utterance":'):
            utterance = json.loads(line.split(b":",1)[1].rstrip(b" ,"))
            if (not isinstance(d,str) or not isinstance(utterance,str) or
                    role != ("SYSTEM" if len(history)%2 else "USER")):
                raise ValueError("unexpected speaker order or layout")
            if role == "USER":
                yield Prefix(d, len(history), utterance, tuple(history))
            history.append(utterance)
            role = None


def target(turn, counts, stats):
    actions = {s: [] for s in SLOTS}
    for f in turn["frames"]:
        for event in f["slots"]:
            s = event["slot"]
            if s not in actions:
                continue
            if f["service"] != "taxi":
                raise ValueError("unexpected service")
            copy = "copy_from" in event
            span = "start" in event or "exclusive_end" in event
            if copy == span:
                raise ValueError("both or neither action")
            if copy:
                source = event["copy_from"]
                if not isinstance(source, str) or not source:
                    raise ValueError("copy source is empty")
                label = "COPY:"+source
                stats["self_copy"] += int(s == source)
            else:
                a, b = event["start"], event["exclusive_end"]
                if not 0 <= a < b <= len(turn["utterance"]) or turn["utterance"][a:b] != event["value"]:
                    raise ValueError("malformed literal")
                label = "LITERAL"
            actions[s].append(label)
    output = []
    for s in SLOTS:
        found = actions[s]
        if len(set(found)) > 1:
            raise ValueError("distinct actions on one training cell")
        stats["duplicate_cells"] += int(len(found)>1)
        label = found[0] if found else "NONE"
        counts[s][label] += 1
        output.append(label)
    return output


def check_rows(rows, split):
    if (len(set(r.key for r in rows)), len(rows)) != EXPECTED[split]:
        raise ValueError("wrong split size")
    if len(set((r.key,r.index) for r in rows)) != len(rows):
        raise ValueError("duplicate keys")


def training():
    rows, answers = [], []
    counts = {s: Counter() for s in SLOTS}
    stats = Counter()
    for k in range(1, NFILES["train"]+1):
        raw = read("train", k)
        prefixes = iter(project(raw))
        for dialogue in json.loads(raw):
            prev = []
            for i, turn in enumerate(dialogue["turns"]):
                if turn["speaker"] == "USER":
                    row = next(prefixes)
                    if row != Prefix(dialogue["dialogue_id"], i, turn["utterance"], tuple(prev)):
                        raise ValueError("projection mismatch")
                    rows.append(row)
                    answers.append(target(turn, counts, stats))
                prev.append(turn["utterance"])
        if next(prefixes, None) is not None:
            raise ValueError("extra projected rows")
    check_rows(rows, "train")
    classes = {s:["NONE","LITERAL"]+sorted(c for c in counts[s] if c.startswith("COPY:")) for s in SLOTS}
    return rows, answers, classes, counts, stats


def blind(split):
    if split not in ("dev", "test"):
        raise ValueError("expected held-out split")
    rows = [r for k in range(1,NFILES[split]+1) for r in project(read(split, k))]
    check_rows(rows, split)
    return rows
