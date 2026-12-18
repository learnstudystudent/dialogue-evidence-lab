"""Read-only verification of frozen action ranks. Does not decode held-out frames."""
from .fit import verify, LOCK, np, text, LOCAL, EXTRA
from .data import HERE, OUT, SLOTS, EXPECTED, MANIFEST, MANIFEST_SHA, digest
from .data import Prefix, training, blind, project, target
from pathlib import Path
from collections import Counter
import json
import argparse

PINS = {"protocol.json": "7d43beae56e5e59f04520c138570613a2c474c93b7f4a42a91516d09d3204496",
        "meta.json": "f14d8ffd2bf24d0cb8114f63bf6470f3e7643023ad382301aee02eb088d49f34", "dev.npz":"00305fa6e5229f14c70ea03ca982755698329f43c209f67371dffb1c30dea8a8", "test.npz":"8092c3b57b685dec34068d3443227aafe22583abbd79aee4d27ac3755014321a"}


def require(condition, why):
    if not condition:
        raise ValueError(why)


def invariance():
    # Unparseable value intentionally placed in a field never read by project().
    demo = b'''    "dialogue_id": "Demo",
        "frames": not a JSON field to be read,
        "speaker": "USER",
        "utterance": "I need a hotel"
        "speaker": "SYSTEM",
        "utterance": "The Regent is a hotel."
        "speaker": "USER",
        "utterance": "A cab to my hotel."
        "speaker": "SYSTEM",
        "utterance": "future text"
'''
    a, current = project(demo)
    b, changed_future = project(demo.replace(b"future text", b"a different reply"))
    require(a == b and current == changed_future and current.index == 2, "future dependency")
    other = Prefix("Other", 0, current.current, ())
    require(all(text(current, c[0]) == text(other, c[0]) for c in LOCAL), "local history leak")
    require(any(text(current, c[0]) != text(other, c[0]) for c in EXTRA), "prefix not responsive")
    # Verify same-action collapse, source identity and strict conflict rejection.
    event = dict(slot=SLOTS[0], copy_from=SLOTS[0], value="hidden")
    frame = dict(service="taxi", slots=[event,event])
    turn = dict(utterance="X", frames=[frame])
    counts, stats = {s:Counter() for s in SLOTS},Counter()
    y = target(turn, counts, stats)
    require(y==["COPY:"+SLOTS[0],"NONE","NONE","NONE"] and stats["duplicate_cells"]==1, "collapse")
    frame["slots"].append(dict(slot=SLOTS[0], start=0, exclusive_end=1, value="X"))
    try:
        target(turn, counts, stats)
    except ValueError as e:
        require("distinct actions" in str(e), "unexpected exception")
    else:
        raise ValueError("conflicting actions not rejected")


def audit(dest):
    verify()
    for f, value in PINS.items():
        require(digest((HERE if f=="protocol.json" else dest)/f)==value, "hash "+f)
    require(digest(MANIFEST)==MANIFEST_SHA, "archive manifest")
    meta = json.loads((dest/"meta.json").read_bytes())
    require(meta["protocol_sha256"]==digest(LOCK), "protocol mismatch")
    invariance()
    tr, answers, classes, counts, stats = training()
    require(meta["classes"]==classes and meta["slots"]==list(SLOTS), "different vocabulary")
    require(meta["train_counts"]==counts and meta["train_checks"]==stats, "bad train counts")
    require(sum(sum(v.values()) for v in counts.values())==len(tr)*4, "incomplete labels")
    known = {r.key for r in tr}
    del tr, answers
    for split in ("dev","test"):
        rows = blind(split)
        ids = {r.key for r in rows}
        require(not ids & known, "dialogue leakage")
        known.update(ids)
        n = EXPECTED[split][1]
        require(meta["sha"][split] == PINS[split+".npz"], "split checksum")
        with np.load(dest / (split+".npz"), allow_pickle=False) as z:
            require(set(z.files)=={"dialogue_id","turn","local_scores","prefix_scores",
                                   "local_confidence","prefix_confidence"}, "unexpected payload")
            require(z["dialogue_id"].dtype.kind=="U" and z["dialogue_id"].tolist()==[r.key for r in rows],
                    "dialogue key order")
            require(z["turn"].dtype==np.int32 and z["turn"].tolist()==[r.index for r in rows], "turn keys")
            for view in ("local","prefix"):
                scores, q = z[view+"_scores"], z[view+"_confidence"]
                require(scores.shape==(n,4,7) and q.shape==(n,4), "rank dimensions")
                require(scores.dtype==q.dtype==np.float32, "rank dtype")
                for j, s in enumerate(SLOTS):
                    valid = len(classes[s])
                    require(np.isfinite(scores[:,j,:valid]).all(), "invalid candidate")
                    require(np.isneginf(scores[:,j,valid:]).all(), "invalid padding")
                idx = np.argsort(-scores,axis=2,kind="stable")
                require(np.array_equal(idx[:,:,0], np.argmax(scores,axis=2)), "tie policy")
                ranked = np.take_along_axis(scores,idx[:,:,:2],axis=2)
                require(np.array_equal(q,ranked[:,:,0]-ranked[:,:,1]), "margin identity")
            print("PASS",split,len(ids),"dialogues",n,"USER turns",n*4,"decisions/model")


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--outdir",type=Path,default=OUT)
    audit(parser.parse_args().outdir)
