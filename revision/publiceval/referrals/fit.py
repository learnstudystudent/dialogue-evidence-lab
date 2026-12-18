"""Blind action-ranking baselines for taxi references from text only."""
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[key] = "1"

from .data import HERE, ROOT, SLOTS, OUT, MANIFEST_SHA, digest, training, blind
from pathlib import Path
from datetime import datetime, timezone
from time import monotonic
from hashlib import sha256
import argparse
import json
import io
import re
import platform
import warnings
import numpy as np
import scipy
import sklearn
from scipy.sparse import hstack
from sklearn.feature_extraction.text import TfidfVectorizer
from sklearn.svm import LinearSVC
from sklearn.exceptions import ConvergenceWarning

LOCK = HERE/"protocol.json"
SEED = 60284
PARAMS = dict(C=4., dual=True, tol=1e-4, max_iter=6000, multi_class="ovr")
LOCAL = [
    ("current", "char", 2, 5, 3, 1.),
    ("current", "word", 1, 2, 2, 1.),
]
EXTRA = [
    ("system", "char", 2, 4, 4, .42),
    ("system", "word", 1, 2, 3, .52),
    ("earlier_user", "word", 1, 2, 4, .47),
    ("earlier_system", "word", 1, 1, 4, .30),
    ("context", "word", 1, 1, 3, .75),
]
# Fixed lexical cues. The underlying slot annotations are never feature inputs.
CUES = {
    "lodging":r"\b(hotels?|guest\s*houses?|accommodation|lodging|stay|staying|nights?|rooms?)\b",
    "dining":r"\b(restaurants?|dinner|lunch|places? to eat|food|cuisine|tables?|meal|dining|eat|reservation)\b",
    "visit":r"\b(attractions?|parks?|swimming|museums?|theat(?:er|re)s?|colleges?|church(?:es)?|cinema|entertainment|concert|sightseeing|galleries|gallery|nightclub|visit)\b",
    "rail":r"\b(trains?|railway|stations?|rail|railroad|tickets?)\b",
    "ride":r"\b(taxis?|cabs?|ride|pick\s*up|pickup|car service|cars?)\b",
    "clock":r"\b(?:[0-2]?\d[:.][0-5]\d|\d{1,2}\s*(?:am|pm)|noon|midnight)\b",
    "destination":r"\b(destination|going to|drop.you|where to|taking you|take you to|headed|going)\b",
    "departure":r"\b(departure|pick(?:ing)? you up|pick.?up|depart|from|leaving|leave)\b",
    "arrival":r"\b(arriv\w*|get there|be there|in time|by)\b",
    "booking":r"\b(book(?:ing|ed)?|reservation|reserve|reference)\b",
    "implicit":r"\b(both|between|two|them|there|that|those|these|it|same)\b",
}
PATTERNS = [(tag, re.compile(pattern, re.I)) for tag, pattern in CUES.items()]


def dumps(d):
    return (json.dumps(d, indent=2, ensure_ascii=False)+"\n").encode()


def commit(f, data):
    f.parent.mkdir(parents=True, exist_ok=True)
    if f.exists():
        if f.read_bytes()!=data:
            raise ValueError("existing output differs: "+str(f))
    else:
        with f.open("xb") as handle:
            handle.write(data)
    return sha256(data).hexdigest()


def spec():
    return dict(source={f:digest(HERE/f) for f in ("data.py","fit.py")},
                evaluation_protocol=digest(HERE.parent/"REFERRAL_PROTOCOL.md"),
                archives=MANIFEST_SHA, slots=SLOTS, seed=SEED, svm=PARAMS,
                target="frames.slots on every USER. NONE / LITERAL / COPY:source",
                vocabulary="per slot [NONE, LITERAL, sorted training COPY strings]",
                local=LOCAL, prefix=LOCAL+EXTRA,
                confidence="float32 difference between top two scores; argmax chooses first maximum",
                malformed_train="stop on collision or malformed span; collapse duplicate actions")


def verify():
    if json.loads(LOCK.read_bytes())["protocol"] != json.loads(dumps(spec())):
        raise RuntimeError("prediction protocol changed")


def cues(text):
    return [name for name, regex in PATTERNS if regex.search(text)]


def context(r):
    earlier = r.history
    recent = cues(earlier[-1]) if earlier else []
    current = cues(r.current)
    observed, order = set(), []
    for text in earlier:
        for tag in cues(text):
            observed.add(tag)
            if tag in ("lodging","dining","visit","rail","ride") and tag not in order:
                order.append(tag)
    tags = ["seen_"+tag for tag in sorted(observed)]
    tags.extend("prior_"+tag for tag in recent)
    tags.extend("step"+str(i)+"_"+tag for i, tag in enumerate(order))
    tags.extend("now_"+tag for tag in current)
    tags.extend("now_"+a+"_prior_"+b for a in current for b in recent)
    tags.extend("now_"+a+"_seen_"+b for a in current for b in sorted(observed))
    # Repeated contiguous word groups are evidence of an explicit repeated name.
    curr = re.findall(r"[a-z0-9]+", r.current.lower())
    past = " "+" ".join(re.findall(r"[a-z0-9]+", " ".join(earlier).lower()))+" "
    for length in (2,3,4):
        if any(" "+" ".join(curr[k:k+length])+" " in past for k in range(len(curr)-length+1)):
            tags.append("overlap"+str(length))
    return " ".join(tags)


def text(r, attr):
    if attr == "current":
        return r.current
    if attr == "system":
        return r.history[-1] if r.history else ""
    if attr == "earlier_user":
        return " ".join(r.history[::2])
    if attr == "earlier_system":
        return " ".join(r.history[1:-1:2])
    if attr == "context":
        return context(r)
    raise ValueError(attr)


def matrix(block, tr, query):
    attr, analyzer, lo, hi, df, scale = block
    params = dict(analyzer=analyzer, ngram_range=(lo,hi), min_df=df, sublinear_tf=True,
                  norm="l2", lowercase=True, dtype=np.float64)
    if analyzer == "word":
        params["token_pattern"] = r"(?u)\b\w+\b"
    vec = TfidfVectorizer(**params)
    train = vec.fit_transform(text(r,attr) for r in tr)
    held = vec.transform(text(r,attr) for r in query)
    return train*scale, held*scale


def make_targets(labels, classes):
    return np.array([[classes[s].index(a) for s,a in zip(SLOTS,row)] for row in labels], dtype=int)


def solve(tx, dx, y, classes, view):
    k = max(len(classes[s]) for s in SLOTS)
    scores = np.full((dx.shape[0],len(SLOTS),k), -np.inf, dtype=np.float32)
    for j,s in enumerate(SLOTS):
        clf = LinearSVC(random_state=SEED+j, **PARAMS)
        clf.fit(tx, y[:,j])
        if clf.classes_.tolist()!=list(range(len(classes[s]))):
            raise RuntimeError("missing training class")
        pred = clf.decision_function(dx)
        if not np.isfinite(pred).all():
            raise ValueError("nonfinite margin")
        scores[:,j,:pred.shape[1]] = pred
        print(view, s, "classes", pred.shape[1], flush=True)
    return scores


def emit(path, rows, tables):
    data = dict(dialogue_id=np.array([r.key for r in rows],dtype=str),
                turn=np.array([r.index for r in rows], dtype=np.int32))
    for name, scores in tables.items():
        ordered = np.sort(scores,axis=2)
        data[name+"_scores"] = scores
        data[name+"_confidence"] = ordered[:,:,-1]-ordered[:,:,-2]
    buf = io.BytesIO()
    np.savez_compressed(buf, **data)
    return commit(path, buf.getvalue())


def run(dest):
    verify()
    warnings.filterwarnings("error", category=ConvergenceWarning)
    start = monotonic()
    tr, actions, classes, counts, stats = training()
    y = make_targets(actions,classes)
    sets = {"dev":blind("dev"),"test":blind("test")}
    ids = [set(r.key for r in x) for x in [tr,*sets.values()]]
    if sum(map(len,ids)) != len(set.union(*ids)):
        raise ValueError("overlapping dialogues")
    query = sets["dev"]+sets["test"]
    tables, dimensions = {}, {}
    blocks = []
    print("TRAIN",len(tr),"USER turns",len(SLOTS),"targets",flush=True)
    for view, extra in [("local",LOCAL),("prefix",EXTRA)]:
        for block in extra:
            blocks.append(matrix(block,tr,query))
        tx, dx = [hstack(x,format="csr") for x in zip(*blocks)]
        dimensions[view] = tx.shape[1]
        print(view,tx.shape,round(monotonic()-start,1),flush=True)
        tables[view] = solve(tx,dx,y,classes,view)
        del tx, dx
    checksums = {}
    offset = 0
    for split, rows in sets.items():
        piece = {view:x[offset:offset+len(rows)] for view,x in tables.items()}
        checksums[split] = emit(dest/(split+".npz"), rows, piece)
        print("FROZEN",split,checksums[split],flush=True)
        offset += len(rows)
    meta = dict(slots=SLOTS, classes=classes, train_counts=counts, train_checks=stats,
                dimensions=dimensions, sha=checksums, protocol_sha256=digest(LOCK),
                turns=dict(train=len(tr),dev=len(sets["dev"]),test=len(sets["test"])),
                versions=dict(python=platform.python_version(),numpy=np.__version__,
                              scipy=scipy.__version__,sklearn=sklearn.__version__))
    print("META",commit(dest/"meta.json",dumps(meta)),"elapsed",round(monotonic()-start,1),flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--outdir",type=Path,default=OUT)
    parser.add_argument("--freeze",action="store_true")
    args = parser.parse_args()
    if args.freeze:
        if not LOCK.exists():
            commit(LOCK,dumps(dict(utc=datetime.now(timezone.utc).isoformat(),protocol=spec())))
        verify()
        print("PROTOCOL",digest(LOCK),flush=True)
    else:
        run(args.outdir)
