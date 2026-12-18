"""Learn group and item scores. Evaluation labels are never loaded here."""
import os
os.environ["OMP_NUM_THREADS"] = "6"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import gc
from time import perf_counter
import json
from hashlib import sha256
import numpy as np
import sklearn
from sklearn.ensemble import HistGradientBoostingClassifier
from threadpoolctl import threadpool_limits
from retrieve import SEED, CACHE

SCALE = 10**9


def weights(model,x,inv):
    p = model.predict_proba(x)[:,1]
    # Undo negative thinning on the odds scale. Integer rounding fixes decoding.
    corrected = p / (p + inv*(1-p))
    return np.floor(SCALE*corrected+0.5).astype(np.int64)


def newmodel():
    return HistGradientBoostingClassifier(loss="log_loss",max_iter=80,learning_rate=0.1,
        max_leaf_nodes=31,min_samples_leaf=40,l2_regularization=1.0,
        early_stopping=False,random_state=SEED)


def train(task,sources):
    xx,yy = [],[]
    for f in sources:
        with np.load(CACHE/f"train_{f}.npz",allow_pickle=False) as d:
            xx.append(d[task+"x"])
            yy.append(d[task+"y"])
    x,y = np.concatenate(xx),np.concatenate(yy)
    del xx,yy
    with threadpool_limits(limits=6,user_api="openmp"):
        model = newmodel().fit(x,y)
    return model,dict(samples=len(y),positive=int(y.sum()),features=x.shape[1])


def main():
    if not __debug__:
        raise RuntimeError("run with assertions")
    start = perf_counter()
    logs = dict(sklearn=sklearn.__version__,numpy=np.__version__,seed=SEED,folds={})
    for hold in range(5):
        training = [f for f in range(4) if f!=hold]
        valid = [hold] if hold<4 else list(range(4))
        label = str(hold) if hold<4 else "all"
        notes = logs["folds"][label] = dict(training=training,evaluation=valid,scores={})
        if hold<4:
            assert not set(training)&set(valid)
        for task,inv in [("g",8),("i",4)]:
            m,notes[task] = train(task,training)
            for fold in valid:
                with np.load(CACHE/f"validation_{fold}.npz",allow_pickle=False) as z:
                    x = z["x"]
                if task=="i":
                    x = x[x[:,0]==1]
                z = weights(m,x,inv)
                notes["scores"][str(fold)+task] = sha256(z.astype("<i8").tobytes()).hexdigest()
                np.save(CACHE/f"score_{label}_{fold}_{task}.npy",z,allow_pickle=False)
                del x,z
            del m
            gc.collect()
            print("trained",label,task,notes[task],round(perf_counter()-start,1),"s",flush=True)
    (CACHE/"fit.json").write_text(json.dumps(logs,indent=2)+"\n",encoding="utf8")


if __name__=="__main__":
    main()
