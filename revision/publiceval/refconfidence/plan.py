"""Precommit the training plan before generating any new OOF predictions."""
from ..referrals import fit as core  # pins numeric libraries to one CPU thread
from ..referrals.data import ROOT, SLOTS, MANIFEST_SHA, MANIFEST, digest
from pathlib import Path
from datetime import datetime, timezone
from hashlib import sha256
import json

HERE = Path(__file__).resolve().parent
OUT = ROOT/"experiments"/"refconfidence"
BASE = ROOT/"experiments"/"referrals"
LOCK = HERE / "plan.json"
SEED = 46917
FOLDS = 4
PARALLEL = 2
LOGISTIC = dict(C=1., penalty="l2", solver="newton-cg", tol=1e-8, max_iter=500, random_state=SEED)
BOOST = dict(loss="log_loss", learning_rate=.065, max_iter=135, max_leaf_nodes=10,
             l2_regularization=12., min_samples_leaf=55, early_stopping=False,
             max_bins=255, random_state=SEED)
FROZEN = {
    "publiceval/referrals/data.py":"0d7c16ce57caed9400aae5bc1478a923f427494419fbcba56483f84f20730554",
    "publiceval/referrals/fit.py":"033d1ff8163b40c73cb2b34a3a9d404ea51b7520a0dbca662d6a6d88096a0675",
    "publiceval/referrals/protocol.json":"7d43beae56e5e59f04520c138570613a2c474c93b7f4a42a91516d09d3204496",
    "experiments/referrals/meta.json":"f14d8ffd2bf24d0cb8114f63bf6470f3e7643023ad382301aee02eb088d49f34",
    "experiments/referrals/dev.npz":"00305fa6e5229f14c70ea03ca982755698329f43c209f67371dffb1c30dea8a8",
    "experiments/referrals/test.npz":"8092c3b57b685dec34068d3443227aafe22583abbd79aee4d27ac3755014321a",
}
FEATURES = [
    "categorical slot, highest and runner-up action, previous and last nonempty same-slot predicted action",
    "top three scores and gaps, fixed action scores, NONE/LITERAL/best COPY scores and ranks, gaps and predicted kinds",
    "all four within-turn gaps and active flags, active count and minimum gap, sibling action kind",
    "previous same-slot margin, recent nonempty count and age for that slot and all-slot active history",
    "turn index, utterance lengths and digits, current/system/previous-prefix occurrence of frozen cue regexes",
    "prior ride recency, prior domain evidence for predicted source, current and previous ride co-occurrence"
]


def write(path, data):
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError("frozen output differs "+str(path))
    else:
        path.parent.mkdir(parents=True,exist_ok=True)
        with path.open("xb") as f:
            f.write(data)
    return sha256(data).hexdigest()


def spec():
    for f, checksum in FROZEN.items():
        if digest(ROOT/f) != checksum:
            raise ValueError("frozen source or score changed " + f)
    if digest(MANIFEST) != MANIFEST_SHA:
        raise ValueError("changed dataset")
    return dict(stage="post-hoc exploratory models for correctness of fixed prefix actions",
                source={n:digest(HERE/n) for n in ("plan.py","oof.py")},
                base=FROZEN, data=MANIFEST_SHA, training_rows=56776, slots=list(SLOTS),
                train_scope="all 227104 slot decisions, unweighted, no resampling or validation tuning",
                y="exact match including source, trained against fold-specific prefix top action",
                folds=FOLDS, group="dialogue_id, GroupKFold(4), no shuffle",
                fit="refit all seven train-fold vectorizers, all four LinearSVCs with original seed+j",
                missing="training fold class with no examples is impossible (-inf); clip only in finite features",
                feature_spec=FEATURES, logistic=LOGISTIC, learned=BOOST,
                coding="one-hot categorical plus standardized numeric for LR, native categorical for HGB",
                prediction="probability correct, float64 rounded to 12 decimals, rows as original prefix NPZ",
                workers=PARALLEL)


def check():
    if json.loads(LOCK.read_bytes())["protocol"] != spec():
        raise ValueError("changed training plan")


if __name__ == "__main__":
    if not LOCK.exists():
        write(LOCK,core.dumps(dict(utc=datetime.now(timezone.utc).isoformat(),protocol=spec())))
    check()
    print("PLAN",digest(LOCK),flush=True)
