"""Offline integrity check for archived predictions without loading holdout labels."""
from pathlib import Path
import argparse
import json
import math
from task import HERE, HASHES, candidates, check, digest, parse, samples, validate_reader_on_train

FROZEN={
    "infer.py":"ca632797205e79e8108991425581f8bb84e2201d49e67ad1435f38812639ce52",
    "task.py":"51b12a23d53678066e4353ecbba809c13f02752f25bcff10debc175601eff800",
}
EXPECTED={"val":4229,"test":4238}


def audit(folder,archives):
    vocabulary=None
    if archives:
        check(42346==validate_reader_on_train(),"training projection")
        vocabulary=candidates()
    for source,h in FROZEN.items():
        check(h==digest(HERE/source),"source drift: "+source)
    count=0
    for split,n in EXPECTED.items():
        p=folder/(split+".jsonl")
        m=json.loads(p.with_suffix(".meta.json").read_text("utf8"))
        for f,h in m["sources"].items():
            check(digest(HERE/f)==h,"source drift: "+f)
        check(m["split"]==split and m["n"]==n,"wrong split or size")
        check(m["corpus_hashes"]==HASHES,"archives mismatch")
        check(m["predictions_sha256"]==digest(p),"output drift")
        check(m["model"]=="Qwen/Qwen2.5-1.5B-Instruct" and
              m["weight_sha256"]=="dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee",
              "unexpected model")
        if vocabulary is None:
            vocabulary=m["vocab"]
        check(m["vocab"]==vocabulary and len(set(vocabulary))==55,"slot inventory")
        ids=[]
        for line in p.read_text("utf-8").splitlines():
            row=json.loads(line)
            check(set(row)=={"dialogue_id","turn","raw","confidence","new_tokens","slots"},"schema")
            check(isinstance(row["dialogue_id"],str) and type(row["turn"]) is int and row["turn"]>=0,
                  "id or turn")
            check(isinstance(row["raw"],str) and row["slots"]==parse(row["raw"],vocabulary),"parse")
            check(math.isfinite(row["confidence"]) and 0<=row["confidence"]<=1,"confidence")
            check(type(row["new_tokens"]) is int and 0<=row["new_tokens"]<=32,"tokens")
            ids.append((row["dialogue_id"],row["turn"]))
        check(len(ids)==len(set(ids))==n,"duplicate or missing prediction")
        if archives:
            check(ids==[(r["dialogue_id"],r["turn"]) for r in samples(split)],"ID alignment")
        count+=n
        print("PASS",split,n,m["predictions_sha256"])
    print("PASS total",count)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--outdir",type=Path,default=HERE)
    parser.add_argument("--archives",action="store_true")
    args=parser.parse_args()
    audit(args.outdir,args.archives)
