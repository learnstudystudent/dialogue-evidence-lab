"""Predict all unseen question and selection pairs. No reference access."""
from collections import Counter
from pathlib import Path
import sys
import os
import json

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from pick import lock, OLD, CACHE, TAGS, NAMES, original,sha,encode
import reader_core as core


def predict(tag,engine,old,seal,tally):
    entries=json.loads((CACHE/f"{tag}.picks.json").read_bytes())
    assert entries["lock"]==seal
    corp,items=original.corpus(tag)
    a=OLD/f"{tag}.picks.jsonl"
    b=OLD/f"{tag}.answers.jsonl"
    u=CACHE/f"{tag}.actions.jsonl"
    assert (sha(a),sha(b),sha(u))==(old["selection"][tag]["sha256"],old["answers"][tag]["sha256"],entries["action_hash"])
    data=list(zip(original.lines(a),original.lines(b),original.lines(u),strict=True))
    assert len(data)==entries["count"]
    dest=CACHE/f"{tag}.answers.jsonl"
    temp=dest.with_suffix(".part")
    added=total=0
    with temp.open("wb") as f:
        for offset in range(0,len(data),128):
            work=[]
            rows=[]
            for (d,t,masks),(d1,t1,answers),(d2,t2,actions,*_) in data[offset:offset+128]:
                assert (d,t)==(d1,t1)==(d2,t2)
                base,fixed,mix=actions
                assert base==masks[NAMES.index("X.D")]
                mapping={}
                for m,v in zip(masks,answers,strict=True):
                    assert mapping.setdefault(tuple(m),v)==v
                out=[]
                for m in [base,fixed]+[x for a,x in mix]:
                    key=tuple(m)
                    if key not in mapping:
                        mapping[key]=len(work)
                        work.append((items[d][1][t],core.materialize(corp,m)))
                    out.append(mapping[key])
                rows.append((d,t,out))
                total+=len(out)
            new=core.read_batch(engine,work)
            added+=len(new)
            for d,t,out in rows:
                f.write(encode([d,t,[new[i] if type(i) is int else i for i in out]]))
            if offset%1024==0:
                print(tag,"question offset",offset,"new contexts",added,flush=True)
    os.replace(temp,dest)
    return dict(**entries,answer_hash=sha(dest),new_contexts=added,all_choices=total,
                new_span_checks=dict(tally))


def run():
    from audit_logits import exhaustive
    seal,old=lock()
    core.CACHE=CACHE
    engine=core.load_model(old["environment"]["device"])
    assert engine[-1]==old["environment"]
    standard=core.best_span
    tally=Counter()
    def checked(a,b,meta):
        exact,n,k=exhaustive(a,b,meta)
        result=standard(a,b,meta)
        assert exact==result
        tally["windows"]+=1
        tally["ties"]+=int(k>1)
        tally["legal_spans"]+=n
        return result
    out={}
    core.best_span=checked
    try:
        for tag in TAGS:
            tally.clear()
            out[tag]=predict(tag,engine,old,seal,tally)
            print("PASS",tag,out[tag],flush=True)
    finally:
        core.best_span=standard
    (CACHE/"reading.json").write_bytes(encode(out))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    run()
