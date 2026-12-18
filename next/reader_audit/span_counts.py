"""Independent counts of legal span pairs; no scores or model parameters."""
from collections import Counter
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import independent as io
from verify import Tokenizer


def count(indices):
    # Each right endpoint counts every legal left endpoint at distance <= 63.
    total=left=0
    for j,end in enumerate(indices):
        while indices[left]<end-63:
            left+=1
        total += j-left+1
    return total


def check_context(q,parts,tok):
    valid = []
    size = 0
    for i,p in enumerate(parts):
        size += int(i>0)
        section = tok.offsets(p)
        valid.append([size+offset for offset,(a,b) in enumerate(section) if p[a:b].strip()])
        size += len(section)
    def value(lo,hi):
        return sum(count([x for x in ids if lo<=x<hi]) for ids in valid)
    width = 508-min(96,len(tok.offsets(q)))
    first = 0
    covered = repetitions = n = 0
    while first<size:
        end = min(size,first+width)
        covered += value(first,end)
        if first:
            repetitions += value(first,first+63)
        n+=1
        if end==size:
            break
        first=end-63
    unique = sum(count(ids) for ids in valid)
    assert covered==unique+repetitions
    return dict(contexts=1,windows=n,legal_spans=covered,distinct_span_slots=unique,
                duplicated_by_overlap=repetitions,long_context=int(n>1))


def one(tag,tok,main):
    book = io.build(tag)
    stats = Counter()
    for d,t,masks,preds,fees in io.lines(tag,book):
        q = book.items[d][3][t]
        seen = set()
        for mask,pred in zip(masks,preds,strict=True):
            if tuple(mask) not in seen:
                seen.add(tuple(mask))
                item = check_context(q,book.parts(mask),tok)
                assert pred[1]==item["windows"]
                stats.update(item)
    assert stats["contexts"]==main["answers"][tag]["distinct_contexts"]
    assert stats["windows"]==main["answers"][tag]["windows"]
    return dict(stats)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    parser = argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    manifest = io.completed()
    tokenizer = Tokenizer()
    out = {"sources":{n:io.digest(HERE/n,True) for n in ("independent.py","verify.py","span_counts.py")}}
    for tag in io.TAGS:
        out[tag] = one(tag,tokenizer,manifest)
        print(tag,out[tag],flush=True)
        tokenizer.offsets.cache_clear()
    dst = HERE/"spans.json"
    if args.record:
        with dst.open("xb") as f:
            f.write((json.dumps(out,indent=2)+"\n").encode())
    else:
        assert json.loads(dst.read_bytes())==out
