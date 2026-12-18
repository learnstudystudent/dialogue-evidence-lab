"""Train on official train only. Emit unlabelled val/test predictions and scores."""
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[key]="1"

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from hashlib import sha256
import argparse
import json
import re
import time
import warnings
import numpy as np
import scipy
from scipy.sparse import hstack
import sklearn
from sklearn.feature_extraction.text import TfidfVectorizer
from sklearn.preprocessing import MultiLabelBinarizer
from sklearn.svm import LinearSVC
from sklearn.ensemble import HistGradientBoostingClassifier
from sklearn.model_selection import GroupKFold
from sklearn.exceptions import ConvergenceWarning
from .data import turns,SUMS,ROOT

HERE=Path(__file__).resolve().parent
OUTPUT=ROOT/"experiments"/"requests"
SEED=2487


def vectorize(tr,evals):
    def features(attr,degree,df):
        vec=TfidfVectorizer(analyzer="char",ngram_range=(1,degree),min_df=df,
            sublinear_tf=True,norm="l2",dtype=np.float64)
        def txt(rows):
            for x in rows:
                yield "^"+re.sub(r"\s+","",getattr(x,attr))+"$"
        vec.fit(txt(tr))
        return [vec.transform(txt(x)) for x in evals]
    # The context branch has smaller norm and cannot access later replies.
    return [hstack((x,y*.42),format="csr") for x,y in
            zip(features("text",4,3),features("prev",3,5))]


def margins(train,y,features,workers):
    def fit(k):
        clf=LinearSVC(C=4,dual=True,random_state=SEED+k,tol=1e-4,max_iter=4000)
        clf.fit(train,y[:,k])
        return clf.decision_function(features)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        return np.stack(list(pool.map(fit,range(y.shape[1]))),axis=1)


def reliability(x,rows):
    """Predict exact-set correctness using margin geometry, text and uncertainty."""
    y=np.sort(x,axis=1)
    absz=np.sort(np.abs(x),axis=1)
    cols=[absz[:,k] for k in range(4)]
    cols.extend([y[:,-k] for k in range(1,5)])
    cols.extend([(x>0).sum(1),np.sum(np.exp(-np.abs(x)*5),axis=1),
                 np.sum(np.maximum(x,0),axis=1),np.argmax(x,axis=1)])
    cols.extend([(np.abs(x)<m).sum(1) for m in (.25,.50,.75,1.)])
    text=[(len(r.text),len(r.prev),r.turn,
           sum(ch in "？，。?！,、；" for ch in r.text),
           sum(w in r.text for w in ("周围","附近","周边","旁边","邻近")),
           sum(w in r.text for w in ("还有","顺便","和","以及","也","还","一起")),
           sum(w in r.text for w in ("推荐","叫","看","找","哪","告诉","想","多少","么")),
           sum(w in r.text for w in ("谢谢","再见","谢了","行了","拜拜","不用了")))
          for r in rows]
    return np.column_stack(cols+[np.array(text)])


def emit(dest,split,rows,m,q,classes):
    lines=[]
    for r,score,p in zip(rows,m,q):
        gap=float(np.abs(score).min())
        # Quality is shared by every proposal. A disagreement costs at least
        # the smallest absolute label margin. The checker uses a strict test.
        d=dict(dialogue_id=r.dialogue_id,turn=r.turn,
            slots=[str(k) for k,z in zip(classes,score) if z>=0],
            confidence=round(float(p),9),gap=round(gap,9),
            logits=[round(float(z),9) for z in score])
        lines.append(json.dumps(d,ensure_ascii=False,separators=(",",":"))+"\n")
    data="".join(lines).encode()
    file=dest/(split+".jsonl")
    if file.exists() and file.read_bytes()!=data:
        raise ValueError("predictions already frozen, choose a different --outdir")
    file.write_bytes(data)
    return sha256(data).hexdigest()


def run(dest,workers):
    warnings.filterwarnings("error",category=ConvergenceWarning)
    started=time.monotonic()
    train=turns("train",labels=True)
    val,test=turns("val"),turns("test")
    if any(x.slots is not None for x in val+test):
        raise ValueError("label leak")
    mlb=MultiLabelBinarizer()
    yt=mlb.fit_transform([r.slots for r in train])
    folds=GroupKFold(n_splits=4)
    split=folds.split(np.zeros(len(train)),groups=[x.dialogue_id for x in train])
    oof=np.empty_like(yt,dtype=float)
    for fold,(a,b) in enumerate(split,1):
        tr,dev=[train[i] for i in a],[train[i] for i in b]
        tx,dx=vectorize(tr,[tr,dev])
        oof[b]=margins(tx,yt[a],dx,workers)
        print("train fold",fold,"dimension",tx.shape,"seconds",round(time.monotonic()-started,1),flush=True)
    exact=np.all((oof>=0)==yt,axis=1).astype(int)
    meta=HistGradientBoostingClassifier(max_iter=120,learning_rate=.075,max_leaf_nodes=10,
        l2_regularization=4.0,min_samples_leaf=60,early_stopping=False,random_state=SEED)
    meta.fit(reliability(oof,train),exact)
    tx,evalx=vectorize(train,[train,val+test])
    scores=margins(tx,yt,evalx,workers)
    confidence=meta.predict_proba(reliability(scores,val+test))[:,1]
    dest.mkdir(parents=True,exist_ok=True)
    n=len(val)
    sums={"val":emit(dest,"val",val,scores[:n],confidence[:n],mlb.classes_),
          "test":emit(dest,"test",test,scores[n:],confidence[n:],mlb.classes_)}
    md=dict(train_size=len(train),oof_correct=int(exact.sum()),seed=SEED,folds=4,
       workers=workers,features=tx.shape[1],classes=mlb.classes_.tolist(),
       sklearn=sklearn.__version__,numpy=np.__version__,scipy=scipy.__version__,
       sha=sums,sources={name:sha256((HERE/name).read_bytes()).hexdigest() for name in ("train.py","data.py")},
       archives=SUMS)
    (dest/"meta.json").write_bytes((json.dumps(md,ensure_ascii=False,indent=2)+"\n").encode())
    print("PASS",sums,round(time.monotonic()-started,1),flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--outdir",type=Path,default=OUTPUT)
    ap.add_argument("--workers",type=int,default=3)
    args=ap.parse_args()
    run(args.outdir,args.workers)
