"""Deterministic solver checks. The --record flag is for rebuilding the reference only."""
from pathlib import Path
import argparse
import json
from . import (validate,validate_marked,validate_confirm,validate_access,validate_compressed,
               validate_cover,validate_risk,validate_window,build_demo)

ROOT=Path(__file__).resolve().parents[1]
CHECKS=(validate,validate_marked,validate_confirm,validate_access,validate_compressed,
        validate_cover,validate_risk,validate_window)


def run(full=False,record=False):
    scores={}
    for m in CHECKS:
        name=m.__name__.split(".")[-1]
        scores[name]=m.result(full)
        print("PASS",name,flush=True)
    scores["demo"]=build_demo.result()
    buf=(json.dumps(scores,sort_keys=True,ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode()
    if full:
        path=ROOT/"reports"/"phase3"/"verification.json"
        if record:
            path.write_bytes(buf)
        if json.loads(path.read_bytes())!=json.loads(buf):
            raise ValueError("verification results changed")
        print("PASS all eight solver reports and interactive states",flush=True)
    return scores


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--full",action="store_true")
    p.add_argument("--record",action="store_true")
    args=p.parse_args()
    run(args.full,args.record)
