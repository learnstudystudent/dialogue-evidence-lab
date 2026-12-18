"""Read-only structural audit. Does not decode any held-out annotation or evaluate accuracy."""
from .plan import digest, LOCK, HERE, BASE, OUT, SLOTS
from .fit import FITLOCK, check_fit, train_data, design, validate_keys
from .replay import PINS
from ..referrals.data import Prefix, blind
import numpy as np
import json


EXPECTED = {
    "plan.json":"8c7cc4126e0dfd46e2e40c6134933f95b1ac620415895a9073999bce58deab10",
    "fit_protocol.json":"87fda76a6e7658ef3e886526cd07155dc0b65fcef2851bdb6645e10eb661569f",
    "meta.json":"931654b0c5fd0f4b68390e639d7367759a2011cc35cc4a1980213e340dc0ffaa",
    "dev.npz":"e50260ae02947a72c0c4697ab62d6756220457d1cc93349c02dabf800e1b3d58",
    "test.npz":"84fc7bb38b6436cb399958a4a772b416520029827aed6d20f7941a44a2a13f4f",
    **PINS,
}


def require(ok, label):
    if not ok:
        raise ValueError(label)


def synthetic(classes):
    rows = [Prefix("X",0,"Book a cab.",()),Prefix("Y",0,"The hotel",()),
            Prefix("X",2,"From there",("Book a cab.","Where from?")),
            Prefix("X",4,"Please go to a train station",("Book a cab.","Where from?","From there","To?"))]
    x = np.random.default_rng(819).normal(size=(4,4,7)).astype(np.float32)
    for j,s in enumerate(SLOTS):
        x[:,j,len(classes[s]):]=-np.inf
    a, names = design(rows,x,classes)
    require(len(names)==87 and a.shape==(16,87), "feature dimensions")
    require(np.array_equal(a[:,names.index("top")].reshape(4,4),x.max(2)), "row-major order")
    require(a[8,names.index("before_ride")]==1 and a[4,names.index("before_ride")]==0,
            "prior lexical context")
    require(np.all(a[4:8,names.index("previous")]==0), "dialogue isolation")
    # Another dialogue and future text/scores must not alter X at turns 0 and 2.
    alt = list(rows)
    alt[1] = Prefix("Y",0,"No taxi, only a museum",())
    alt[3] = Prefix("X",4,"I changed my mind",rows[3].history)
    xx=x.copy()
    xx[[1,3]] *= 3.
    b, _ = design(alt,xx,classes)
    early = [0,1,2,3,8,9,10,11]
    require(np.array_equal(a[early],b[early]), "future or cross-dialogue contamination")


def audit():
    check_fit()
    for name, value in EXPECTED.items():
        folder = HERE if name in ("plan.json","fit_protocol.json") else OUT
        require(digest(folder/name)==value, "checksum "+name)
    meta = json.loads((OUT/"meta.json").read_bytes())
    require(meta["plan_sha256"]==digest(LOCK) and meta["fit_protocol_sha256"]==digest(FITLOCK),"protocol")
    require(meta["oof_meta_sha256"]==digest(OUT/"oof_meta.json"), "OOF metadata")
    train, scores, classes, y = train_data(OUT)
    require(scores.shape==(56776,4,7) and y.shape==(56776,4), "OOF coverage")
    require(meta["slots"]==list(SLOTS) and meta["training_decisions"]==y.size, "order or size")
    require(meta["train_oof_errors"]==int((1-y).sum()), "train response")
    synthetic(classes)
    ids = {r.key for r in train}
    del train, scores, y
    with np.load(OUT/"train_oof.npz", allow_pickle=False) as z:
        require(set(z.files)=={"dialogue_id","turn","fold","prefix_scores"}, "unexpected OOF fields")
        groups = {}
        for k,f in zip(z["dialogue_id"],z["fold"]):
            require(groups.setdefault(str(k),int(f))==int(f), "split dialogue")
        require(len(groups)==8437 and set(groups.values())=={1,2,3,4}, "training partition")
    print("PASS",len(groups),"OOF groups and chronological feature checks",flush=True)
    for split, n in (("dev",7374),("test",7372)):
        rows = blind(split)
        block = {r.key for r in rows}
        require(len(block)==1000 and not ids & block,"overlap")
        ids.update(block)
        file = split+".npz"
        require(meta["sha"][split]==EXPECTED[file],"wrong output hash")
        with np.load(BASE/file, allow_pickle=False) as src, np.load(OUT/file, allow_pickle=False) as z:
            require(set(z.files)=={"dialogue_id","turn","logistic","learned"},"unexpected fields")
            validate_keys(rows,z)
            for key in ("dialogue_id","turn"):
                require(z[key].dtype==src[key].dtype and np.array_equal(z[key],src[key]),"alignment")
            for model in ("logistic","learned"):
                x = z[model]
                require(x.shape==(n,4) and x.dtype==np.float64,"shape or precision")
                require(np.isfinite(x).all() and (x>=0).all() and (x<=1).all(),"invalid probability")
        print("PASS",split,n,"turns",n*4,"slot decisions per model")


if __name__=="__main__":
    audit()
