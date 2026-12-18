"""Fit two reliability functions without changing any prefix decision."""
from .plan import BASE, OUT, HERE, SLOTS, LOCK, LOGISTIC, BOOST, core, check, digest, write
from .oof import partition
from ..referrals.data import training, blind
from sklearn.linear_model import LogisticRegression
from sklearn.ensemble import HistGradientBoostingClassifier
from sklearn.preprocessing import OneHotEncoder, StandardScaler
from sklearn.exceptions import ConvergenceWarning
from scipy.sparse import hstack, csr_matrix
from pathlib import Path
from datetime import datetime, timezone
import numpy as np
import argparse
import warnings
import json
import io


FITLOCK = HERE/"fit_protocol.json"
CAT = ["slot", "winner", "runner", "previous", "past_action"]


def spec():
    check()
    return dict(plan_sha256=digest(LOCK), code_sha256=digest(HERE/"fit.py"), categorical=CAT,
                target="binary exact action match against the OOF prefix argmax",
                rows="all actions, including all NONE; no subsampling", saved_decimals=12)


def check_fit():
    if json.loads(FITLOCK.read_bytes())["protocol"] != spec():
        raise ValueError("reliability code changed")


def validate_keys(rows, z):
    if z["dialogue_id"].tolist() != [r.key for r in rows] or z["turn"].tolist() != [r.index for r in rows]:
        raise ValueError("misaligned scores")


def train_data(dest):
    metadata = json.loads((dest/"oof_meta.json").read_bytes())
    if metadata["train_oof_sha256"] != digest(dest/"train_oof.npz") or metadata["plan_sha256"] != digest(LOCK):
        raise ValueError("invalid OOF cache")
    rows, acts, classes, _, _ = training()
    if metadata["classes"] != classes or metadata["slots"] != list(SLOTS):
        raise ValueError("incorrect class mapping")
    with np.load(dest/"train_oof.npz",allow_pickle=False) as z:
        validate_keys(rows,z)
        scores, fold = z["prefix_scores"], z["fold"]
    target = core.make_targets(acts, classes)
    for k, (a,b) in enumerate(partition(rows),1):
        if not np.all(fold[b]==k):
            raise ValueError("fold inconsistency")
        for j in range(len(SLOTS)):
            allowed = np.isin(np.arange(scores.shape[2]), np.unique(target[a,j]))
            if not np.all(np.isfinite(scores[b,j])==allowed):
                raise ValueError("unseen class included in training fold")
    correct = (scores.argmax(axis=2) == target).astype(np.int8)
    return rows, scores, classes, correct


def prediction_history(rows, win, gap, global_ids):
    # Every history dictionary is updated strictly after the current row.
    n = len(rows)
    prev = np.zeros((n,4),int)
    past = np.zeros((n,4),int)
    prev_gap = np.zeros((n,4))
    age = np.zeros((n,4),int)
    recent = np.zeros((n,4),int)
    nonempty = np.zeros((n,4),int)
    histories = {}
    for i,r in enumerate(rows):
        ids = histories.setdefault(r.key,[])
        if ids:
            k = ids[-1]
            if rows[k].index >= r.index:
                raise ValueError("unexpected chronology")
            prev[i] = global_ids[k]+1
            prev_gap[i] = gap[k]
            present = win[k] != 0
            past[i] = np.where(present, global_ids[k]+1, past[k])
            age[i] = np.where(present,1,np.where(age[k],age[k]+1,0))
            recent[i] = np.sum(win[ids[-3:]]!=0,axis=0)
            nonempty[i] = nonempty[k]+present
        ids.append(i)
    return dict(previous=prev,past_action=past,previous_gap=prev_gap,nonempty_age=age,
                recent_nonempty=recent,history_count=nonempty,
                history_total=np.repeat(nonempty.sum(1)[:,None],4,axis=1))


def language(rows):
    # The role sequence is fixed by the projection. Cache only earlier cue flags.
    names = list(core.CUES)
    cache = {}
    features = []
    for r in rows:
        previous = r.history[-1] if r.history else ""
        has = set(core.cues(r.current))
        sys = set(core.cues(previous))
        old, since_ride = cache.get(r.key,(set(),0))
        before = old | sys
        if "ride" in sys:
            since_ride = 1
        flags = dict(turn=r.index, length=len(r.current), prior_length=len(previous),
                     digits=sum(ch.isdigit() for ch in r.current),
                     prior_digits=sum(ch.isdigit() for ch in previous), ride_age=since_ride,
                     ride_both=int("ride" in before and "ride" in has))
        for k, values in (("now",has),("system",sys),("before",before)):
            flags.update({k+"_"+name:int(name in values) for name in names})
        features.append(flags)
        cache[r.key] = (before | has, 1 if "ride" in has else (since_ride+1 if since_ride else 0))
    return {key:np.array([item[key] for item in features]) for key in features[0]}


def design(rows, raw, classes):
    n = len(rows)
    if raw.shape != (n,4,7):
        raise ValueError("unexpected score dimensions")
    order = np.argsort(-raw, axis=2, kind="stable")
    w = order[:,:,0]
    strongest = np.take_along_axis(raw,order[:,:,:3],axis=2)
    if not np.all(np.isfinite(strongest)):
        raise ValueError("too few observed classes")
    a,b,c = [strongest[:,:,k] for k in range(3)]
    gap = a-b
    vocab = sorted(set().union(*[classes[s] for s in SLOTS]))
    ids = np.zeros((4,7),dtype=int)
    for j,s in enumerate(SLOTS):
        ids[j,:len(classes[s])] = [vocab.index(name) for name in classes[s]]
    j = np.broadcast_to(np.arange(4),(n,4))
    highest = ids[j,w]
    runner = ids[j,order[:,:,1]]
    no = raw[:,:,0]
    lit = raw[:,:,1]
    copied = raw[:,:,2:].max(2)
    if not (np.isfinite(no).all() and np.isfinite(lit).all() and np.isfinite(copied).all()):
        raise ValueError("missing entire action family")
    local = dict(slot=j,winner=highest,runner=runner,top=a,second=b,third=c,
                 gap=gap,gap23=b-c,gap13=a-c,none_score=no,literal_score=lit,copy_score=copied,
                 active_gap=np.maximum(lit,copied)-no,literal_gap=lit-copied,
                 none_rank=(raw>no[:,:,None]).sum(2),literal_rank=(raw>lit[:,:,None]).sum(2),
                 copy_rank=(raw>copied[:,:,None]).sum(2),is_none=w==0,is_literal=w==1,is_copy=w>=2,
                 sibling_copy=w[:,[1,0,3,2]]>=2,sibling_literal=w[:,[1,0,3,2]]==1)
    for col in range(7):
        local["candidate_"+str(col)] = np.where(np.isfinite(raw[:,:,col]),raw[:,:,col],-8.)
    local.update(prediction_history(rows,w,gap,highest))
    shared = language(rows)
    shared.update(active_count=(w!=0).sum(1),min_gap=gap.min(1))
    for k in range(4):
        shared["slot_gap_"+str(k)] = gap[:,k]
        shared["slot_active_"+str(k)] = (w[:,k]!=0)
    # Source-domain matches depend on the model's action, never the annotated source.
    supported = np.zeros((n,4),dtype=int)
    for code, label in enumerate(vocab):
        if not label.startswith("COPY:"):
            continue
        domain = label[5:].split("-",1)[0]
        cue = {"hotel":"lodging","restaurant":"dining","train":"rail","taxi":"ride",
               "attraction":"visit"}.get(domain)
        if cue:
            supported += (highest==code)*shared["before_"+cue][:,None]
    local["earlier_source_evidence"] = supported
    columns = list(local)+list(shared)
    if len(set(columns)) != len(columns):
        raise ValueError("duplicate features")
    x = np.column_stack([a.reshape(-1) for a in local.values()]+
                        [np.repeat(v,4) for v in shared.values()]).astype(float)
    if not np.isfinite(x).all():
        raise ValueError("nonfinite feature")
    return x,columns


class Models:
    def linear_design(self,x):
        return hstack((csr_matrix(self.scaler.transform(x[:,self.num])),
                       self.encoder.transform(x[:,self.cats])),format="csr")

    def fit(self,x,names,correct):
        y = correct.reshape(-1)
        self.columns = names
        self.cats = [names.index(c) for c in CAT]
        self.num = [j for j,c in enumerate(names) if c not in CAT]
        self.scaler = StandardScaler().fit(x[:,self.num])
        self.encoder = OneHotEncoder(sparse_output=True,handle_unknown="ignore").fit(x[:,self.cats])
        z = self.linear_design(x)
        self.linear = LogisticRegression(**LOGISTIC).fit(z,y)
        print("LOGISTIC",z.shape,self.linear.n_iter_.tolist(),flush=True)
        del z
        self.tree = HistGradientBoostingClassifier(categorical_features=self.cats,**BOOST).fit(x,y)
        if self.tree.classes_.tolist()!=[0,1] or self.linear.classes_.tolist()!=[0,1]:
            raise ValueError("unexpected classes")
        print("HGB",x.shape,self.tree.n_iter_,flush=True)

    def predict(self,x,names):
        if names!=self.columns:
            raise ValueError("changed features")
        lr = self.linear.predict_proba(self.linear_design(x))[:,1]
        hgb = self.tree.predict_proba(x)[:,1]
        return {"logistic":lr.reshape(-1,4).round(12),"learned":hgb.reshape(-1,4).round(12)}


def run(dest,save=write):
    check_fit()
    warnings.filterwarnings("error",category=ConvergenceWarning)
    tr,scores,classes,correct = train_data(dest)
    x,names = design(tr,scores,classes)
    print("TRAIN",x.shape,"OOF errors",int((1-correct).sum()),flush=True)
    clf = Models()
    clf.fit(x,names,correct)
    del x,tr,scores
    checksums = {}
    for split in ("dev","test"):
        rows = blind(split)
        with np.load(BASE/(split+".npz"),allow_pickle=False) as z:
            validate_keys(rows,z)
            d,t,raw = z["dialogue_id"],z["turn"],z["prefix_scores"]
        pred = clf.predict(*design(rows,raw,classes))
        if not all(np.isfinite(v).all() and (v>=0).all() and (v<=1).all() for v in pred.values()):
            raise ValueError("invalid confidence")
        buf = io.BytesIO()
        np.savez_compressed(buf,dialogue_id=d,turn=t,**pred)
        checksums[split] = save(dest/(split+".npz"),buf.getvalue())
        print("FROZEN",split,checksums[split],flush=True)
    meta = dict(plan_sha256=digest(LOCK),fit_protocol_sha256=digest(FITLOCK),
                oof_meta_sha256=digest(dest/"oof_meta.json"),columns=names,slots=list(SLOTS),
                training_decisions=int(correct.size),train_oof_errors=int((1-correct).sum()),
                lr_iterations=int(clf.linear.n_iter_[0]),boost_iterations=int(clf.tree.n_iter_),
                sha=checksums)
    print("META",save(dest/"meta.json",core.dumps(meta)),flush=True)


if __name__=="__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--freeze",action="store_true")
    p.add_argument("--outdir",type=Path,default=OUT)
    args = p.parse_args()
    if args.freeze:
        if not FITLOCK.exists():
            write(FITLOCK,core.dumps(dict(utc=datetime.now(timezone.utc).isoformat(),protocol=spec())))
        check_fit()
        print("FIT PROTOCOL",digest(FITLOCK),flush=True)
    else:
        run(args.outdir)
