"""Train-only labels. Held-out access uses four top-level fields in the pinned layout."""
from ..data import Turn
from .fetch import DATA, ROOT, HERE, COUNTS, REV, sha256
import json

OUT = ROOT / "experiments" / "multiwoz"
ARCHIVES = HERE / "archives.json"
MANIFEST = "4284dced663173320aaafb1fc762ba7e85ae567132743459fc89fa21c1e748f5"


def read(split, index):
    manifest = ARCHIVES.read_bytes()
    if sha256(manifest).hexdigest() != MANIFEST:
        raise RuntimeError("archive manifest changed")
    path = f"{split}/dialogues_{index:03}.json"
    data = (DATA / path).read_bytes()
    if sha256(data).hexdigest() != json.loads(manifest)["files"][path]["sha256"]:
        raise ValueError("archive mismatch: " + path)
    return data


def project(raw):
    """Decode only ID, role, turn index and text. Never parse the nested frames."""
    dialogue = None
    counter = 0
    prev = ""
    role = turn = None
    for line in raw.splitlines():
        if line.startswith(b'    "dialogue_id":'):
            dialogue = json.loads(line.split(b":", 1)[1].rstrip(b" ,"))
            counter, prev = 0, ""
        elif line.startswith(b'        "speaker":'):
            role = json.loads(line.split(b":", 1)[1].rstrip(b" ,"))
        elif line.startswith(b'        "turn_id":'):
            turn = int(json.loads(line.split(b":", 1)[1].rstrip(b" ,")))
        elif line.startswith(b'        "utterance":'):
            text = json.loads(line.split(b":", 1)[1].rstrip(b" ,"))
            if (not isinstance(dialogue, str) or turn != counter or
                    role != ("SYSTEM" if counter % 2 else "USER")):
                raise ValueError("layout mismatch")
            if role == "USER":
                yield Turn(dialogue, turn, prev, text, None)
                prev = ""
            else:
                prev = text
            counter += 1
            role = turn = None


def training():
    rows = []
    for k in range(1, COUNTS["train"]+1):
        raw = read("train", k)
        projected = iter(project(raw))
        for d in json.loads(raw):
            for i, t in enumerate(d["turns"]):
                if t["speaker"] != "USER":
                    continue
                item = next(projected)
                prev = d["turns"][i-1]["utterance"] if i else ""
                if item != Turn(d["dialogue_id"], i, prev, t["utterance"], None):
                    raise ValueError("label-blind parser mismatch")
                labels = tuple(sorted({s for frame in t["frames"]
                                       for s in frame["state"]["requested_slots"]}))
                rows.append(Turn(item.dialogue_id, i, item.prev, item.text, labels))
        if next(projected, None) is not None:
            raise ValueError("extra rows")
    if (len(rows), len(set(r.dialogue_id for r in rows))) != (56776, 8437):
        raise ValueError("training data size mismatch")
    return rows


def blind(split):
    if split not in ("dev", "test"):
        raise ValueError("dev/test required")
    rows = [r for k in range(1, COUNTS[split]+1) for r in project(read(split, k))]
    if not rows or len(set((r.dialogue_id, r.turn) for r in rows)) != len(rows):
        raise ValueError("invalid held-out keys")
    return rows
