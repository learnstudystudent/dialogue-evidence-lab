"""Optional exact-span replay. Run only after final predictions and scores exist.

The reader and frozen files remain unmodified. No question or answer is printed.
Use --record for the first aggregate, then omit it to verify without overwriting.
"""
from __future__ import annotations
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import independent as io
import numpy as np


def exhaustive(start,end,metadata):
    """Enumerate all viable endpoint pairs by start, then end, in float64."""
    n = len(metadata)
    if not n or all(p is None for p in metadata):
        return None,0,0
    assert min(len(start),len(end))>=n
    owner = np.fromiter((-1 if m is None else m[0] for m in metadata),np.int32,count=n)
    assert len({m[3]-j for j,m in enumerate(metadata) if m is not None})==1
    left = np.asarray(start[:n],dtype=np.float64)
    right = np.asarray(end[:n],dtype=np.float64)
    assert np.isfinite(left).all() and np.isfinite(right).all()
    # Column d pairs start i with end i+d. Invalid or padded positions never compete.
    def table(a,fill):
        return np.lib.stride_tricks.sliding_window_view(np.pad(a,(0,63),constant_values=fill),64)
    valid = (owner[:,None]>=0)&(owner[:,None]==table(owner,-2))
    sums = left[:,None]+table(right,0.)
    sums[~valid] = -np.inf
    i,delta = divmod(int(sums.argmax()),64)
    j = i+delta
    val = float(sums[i,delta])
    a,b = metadata[i],metadata[j]
    assert a[0]==b[0] and a[1]<b[2] and 0<=j-i<64
    return (val,-a[3],-b[3],a[0],a[1],b[2]),int(valid.sum()),int((sums==val).sum())


def winner(options):
    seq = [x for x in options if x is not None]
    return min(seq,key=lambda x:(-x[0],-x[1],-x[2])) if seq else None


def positions(v,parts):
    if v is None:
        return None
    k,left,right = v[3:]
    assert 0<=k<len(parts) and 0<=left<right<=len(parts[k]) and parts[k][left:right].strip()
    return [k,left,right]


def replay_batch(core,engine,group,counts):
    # Keep exactly the original batching, padding and stable length ordering.
    jobs,refs = [],[]
    for question,parts,expected in group:
        n=cut=tokens=0
        for token_ids,offset,meta,cut in core.windows(engine[1],question,parts):
            jobs.append(((len(refs),n),token_ids,offset,meta))
            n+=1
            tokens+=len(token_ids)
            assert len(token_ids)<=512 and offset+len(meta)+1==len(token_ids)
        assert expected[1:]==[n,int(cut),tokens]
        refs.append((parts,expected[0],[],[]))
    native = core.best_span
    def watched(left,right,meta):
        v = native(left,right,meta)
        brute,total,ties = exhaustive(left,right,meta)
        counts["windows"] += 1
        counts["legal_spans"] += total
        counts["window_ties"] += int(ties>1)
        counts["no_valid_span"] += int(brute is None)
        counts["window_disagreement"] += int(v!=brute)
        return v,brute
    core.best_span = watched
    try:
        for (k,n),(v,brute) in core.infer(engine,jobs):
            parts,_,observed,checked = refs[k]
            positions(v,parts)
            positions(brute,parts)
            observed.append(v)
            checked.append(brute)
    finally:
        core.best_span = native
    for parts,expected,observed,checked in refs:
        highest = max((v for v in observed if v is not None),default=None)
        exact = winner(checked)
        counts["contexts"] += 1
        counts["multi_window"] += int(len(observed)>1)
        counts["cross_window_ties"] += int(exact is not None and
            sum(v is not None and v[0]==exact[0] for v in checked)>1)
        counts["span_disagreement"] += int(highest!=exact)
        counts["replay_disagreement"] += int(positions(highest,parts)!=expected)
        counts["exhaustive_disagreement"] += int(positions(exact,parts)!=expected)


def replay_one(core,engine,tag,report):
    layout = io.build(tag)
    counts = Counter()
    batch = []
    for d,t,masks,preds,fees in io.lines(tag,layout):
        seen = {}
        for mask,pred in zip(masks,preds):
            k = tuple(mask)
            if k not in seen:
                seen[k] = pred
                batch.append((layout.items[d][3][t],layout.parts(mask),pred))
            assert pred==seen[k]
            counts["returned"]+=1
        counts["questions"]+=1
        if counts["questions"]%128==0:
            replay_batch(core,engine,batch,counts)
            batch = []
            if counts["questions"]%1024==0:
                print("checked",tag,counts["questions"],counts["windows"],flush=True)
    if batch:
        replay_batch(core,engine,batch,counts)
    ref = report["answers"][tag]
    assert counts["questions"]==ref["nonfirst"] and counts["contexts"]==ref["distinct_contexts"]
    assert counts["windows"]==ref["windows"] and counts["returned"]==4*counts["questions"]
    counts["all_equal"] = all(n==0 for s,n in counts.items() if s.endswith("_disagreement"))
    print(tag,dict(counts),flush=True)
    return dict(counts)


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    parser.add_argument("--device",choices=("cuda","cpu"))
    args = parser.parse_args()
    report = io.completed()
    dest = HERE/"logits.json"
    if args.record and dest.exists():
        raise FileExistsError("Refusing to overwrite earlier aggregate")
    environment = report["environment"]
    device = args.device or environment["device"]
    if device!=environment["device"]:
        raise ValueError("Original device required for the replay")
    cache = HERE/".cache"
    cache.mkdir(exist_ok=True)
    os.environ.update(TORCH_HOME=str(cache/"torch"),CUDA_CACHE_PATH=str(cache/"cuda"),
                      HF_HOME=str(cache/"hf"),PYTHONDONTWRITEBYTECODE="1")
    sys.path.insert(0,str(io.READER))
    import reader_core as core
    # Only the runtime caches move. reader_model.fetch() keeps the original
    # pinned model directory open for reads and never downloads missing files.
    core.CACHE = cache
    engine = core.load_model(device)
    assert engine[-1]==environment
    tests = {tag:replay_one(core,engine,tag,report) for tag in io.TAGS}
    del engine
    assert io.completed()==report
    out = dict(source_sha256=io.digest(io.READER/"results.json",True),
               audit_sha256=io.digest(Path(__file__),True),datasets=tests)
    if args.record:
        with dest.open("xb") as f:
            f.write((json.dumps(out,indent=2)+"\n").encode())
    else:
        assert json.loads(dest.read_bytes())==out
    if not all(v["all_equal"] for v in tests.values()):
        raise RuntimeError("At least one disagreement. Original files were not modified.")
    print("PASS all spans and predictions matched",flush=True)


if __name__=="__main__":
    main()
