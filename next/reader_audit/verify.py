"""Read-only independent reconstruction of both reader cohorts and answer scores.

Uses only public corpus bytes, the tokenizer files and finalized output positions.
Neither the reader's model nor any scoring or retrieval code is loaded.
"""
from __future__ import annotations
import argparse
from collections import Counter,defaultdict
from functools import lru_cache
from hashlib import sha1
from itertools import chain
import json
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import independent as io

ASCII_PUNCT = {chr(n) for a,b in ((33,47),(58,64),(91,96),(123,126)) for n in range(a,b+1)}
ARTICLES = {"a","an","the"}


def normal(raw):
    lowered = raw.strip().lower()
    stripped = "".join(ch for ch in lowered if ch not in ASCII_PUNCT)
    parts = re.split(r"(\w+)",stripped)
    n = "".join(" " if token in ARTICLES else token for token in parts)
    return " ".join(n.split()) or lowered


def metric(raw,refs):
    guess = normal(raw)
    attempts = {normal(ref) for ref in refs}
    assert attempts and "" not in attempts
    if not guess:
        return (0.,0.)
    x = guess.split()
    best = 0.
    for y in attempts:
        words = y.split()
        matches = sum(min(x.count(t),words.count(t)) for t in set(x)&set(words))
        best = max(best,(2*matches)/(len(x)+len(words)))
    return best,float(guess in attempts)


def locate(index,body,entry,coqa):
    a = entry["span_start" if coqa else "answer_start"]
    value = entry["span_text" if coqa else "text"]
    if type(a) is not int or a<0 or not value.strip():
        return frozenset()
    b = a+len(value)
    if coqa:
        if b!=entry["span_end"]:
            return frozenset()
    elif value.strip()=="CANNOTANSWER":
        return frozenset()
    if body[a:b]!=value:
        return frozenset()
    while body[a].isspace():
        a+=1
    while body[b-1].isspace():
        b-=1
    take = frozenset(s for s in index.doc[body]
        if not (index.spans[s][1]>=b or index.spans[s][2]<=a))
    assert take and index.spans[min(take)][1]<=a and index.spans[max(take)][2]>=b
    return take


def labels(tag,index,d,t,facts):
    _,_,body,_,obj = index.items[d]
    if tag=="quac":
        refs = []
        groups = set()
        for ref in obj[t]["answers"]:
            g = locate(index,body,ref,False)
            if g:
                groups.add(g)
                refs.append(ref["text"])
            else:
                facts["rejected_references"]+=1
        if refs:
            facts["valid_references"] += len(refs)
            facts["multiple_valid_references"] += int(len(refs)>1)
            facts["multiple_normalized_answers"] += int(len(set(map(normal,refs)))>1)
        return groups,refs

    primary = obj["answers"][t]
    expected = obj["questions"][t]["turn_id"]
    answer = primary["input_text"]
    text = normal(answer)
    g = locate(index,body,primary,True)
    def reject(reason):
        facts[reason]+=1
        return set(),[]
    if not g or primary["turn_id"]!=expected or text in ("","unknown"):
        return reject("invalid_primary")
    phrase = primary["span_text"].strip()
    if body.index(phrase)!=body.rindex(phrase):
        return reject("nonunique_rationale")
    extra = [v[t] for v in obj["additional_answers"].values() if len(v)>t]
    if len(extra)!=3 or any(q["turn_id"]!=expected for q in extra):
        return reject("missing_or_wrong_turn")
    if any(normal(q["input_text"])!=text for q in extra):
        return reject("answer_disagreement")
    blank = 0
    for q in extra:
        if (q["span_start"],q["span_end"],q["span_text"].strip())==(-1,-1,""):
            blank+=1
            continue
        if locate(index,body,q,True)!=g:
            return reject("rationale_disagreement")
    facts["equivalent_additional_answers"] += len(extra)
    facts["permitted_absent_rationales"] += blank
    facts["yes_or_no_included"] += int(text in ("yes","no"))
    return {g},[answer]


class Tokenizer:
    """Separate tokenizer construction using only vocab, merges and special tokens."""
    def __init__(self):
        os.environ["TOKENIZERS_PARALLELISM"]="false"
        from tokenizers import Tokenizer as Raw, AddedToken, models, pre_tokenizers,processors
        base = io.CACHE/"roberta-base-squad2"
        manifest = {"merges.txt":"226b0752cac7789c48f0cb3ec53eda48b7be36cc",
            "vocab.json":"0a39732b2d8be8e493cab3da68b68cc3e28221de",
            "special_tokens_map.json":"e97d1993365bb21c88f390e8703e4c1af564821f"}
        for path,token in manifest.items():
            raw = (base/path).read_bytes()
            assert sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()==token
        self.backend = Raw(models.BPE.from_file(str(base/"vocab.json"),str(base/"merges.txt")))
        self.backend.pre_tokenizer = pre_tokenizers.ByteLevel(add_prefix_space=False)
        self.backend.post_processor = processors.RobertaProcessing(
            sep=("</s>",2),cls=("<s>",0),trim_offsets=True,add_prefix_space=False)
        specials = json.loads((base/"special_tokens_map.json").read_bytes())
        for data in specials.values():
            self.backend.add_special_tokens([AddedToken(**data,special=True)])
        assert self.backend.get_vocab_size()==50265

    @lru_cache(maxsize=8192)
    def offsets(self,text):
        return tuple(self.backend.encode(text,add_special_tokens=False).offsets)


def dimensions(query,total):
    used = min(query,96)
    capacity = 508-used
    stride = capacity-63
    n = 0 if not total else max(1,(total-63+stride-1)//stride)
    tokens = n*(used+4)+total+63*max(n-1,0)
    return n,int(bool(n) and query>96),tokens,capacity,stride


def verify_position(segments,offsets,query_tokens,pred):
    where,windows,cut,tokens = pred
    assert all(type(v) is int and v>=0 for v in (windows,cut,tokens))
    size = sum(map(len,offsets))+max(0,len(offsets)-1)
    n,cost,volume,room,step = dimensions(query_tokens,size)
    assert (n,cost,volume)==(windows,cut,tokens)
    if where is None:
        assert not any(s[a:b].strip() for s,sub in zip(segments,offsets,strict=True) for a,b in sub)
        return ""
    assert type(where) is list and len(where)==3 and all(type(v) is int for v in where)
    segment,start,end = where
    assert 0<=segment<len(segments)
    raw,indices = segments[segment],offsets[segment]
    assert 0<=start<end<=len(raw) and raw[start:end].strip()
    base = segment+sum(map(len,offsets[:segment]))
    l = [base+i for i,(a,b) in enumerate(indices) if a==start and raw[a:b].strip()]
    r = [base+i for i,(a,b) in enumerate(indices) if b==end and raw[a:b].strip()]
    assert any(0<=j-i<=63 and any(w*step<=i and j<w*step+room for w in range(n)) for i in l for j in r)
    return raw[start:end].strip()


def inspect(tag,report,tokenizer):
    index = io.build(tag)
    metadata,groups = Counter(),Counter()
    prepared = []
    for d,t,masks,preds,fees in io.lines(tag,index):
        question = index.items[d][3][t]
        length = len(tokenizer.offsets(question))
        by_selection = {}
        guesses = []
        for mask,pred in zip(masks,preds,strict=True):
            key = tuple(mask)
            if key not in by_selection:
                parts = index.parts(mask)
                char = [tokenizer.offsets(p) for p in parts]
                value = verify_position(parts,char,length,pred)
                by_selection[key] = pred,value
                metadata["contexts"]+=1
                metadata["windows"]+=pred[1]
                metadata["no_answers"]+=int(not value)
            original,value = by_selection[key]
            assert original==pred
            guesses.append(value)
        prepared.append((d,t,masks,fees,guesses,preds))
    meta = report["answers"][tag]
    assert metadata["windows"]==meta["windows"] and metadata["contexts"]==meta["distinct_contexts"]
    assert len(prepared)==meta["nonfirst"]
    metadata["nonfirst"] = len(prepared)
    rows = []
    # Labels are used only after every predicted character range has been checked.
    for d,t,masks,fees,guesses,preds in prepared:
        targets,refs = labels(tag,index,d,t,groups)
        if not targets:
            assert not refs
            continue
        scores = [metric(pred,refs) for pred in guesses]
        hits = [int(any(g<=set(mask) for g in targets)) for mask in masks]
        notes = [[*pr[1:],int(not answer),int(pr[1]>1)] for answer,pr in zip(guesses,preds,strict=True)]
        rows.append((d,hits,fees,scores,notes))
    metadata["scored"] = len(rows)
    assert len(rows)==dict(quac=4935,coqa=2588)[tag]
    if tag=="coqa":
        assert groups["equivalent_additional_answers"]==3*len(rows)
    summary = aggregate(rows)
    assert summary==report["results"][tag]
    base = json.loads((io.ROOT/f"fusion_transfer/{tag}.json").read_bytes())["all" if tag=="quac" else "strict"]
    assert base["dialogs"]==summary["dialogs"] and base["n"]==summary["n"]
    for method,v in summary["models"].items():
        assert base["cap_F_words"]["hits"][method]==v["hits"]
        assert base["cap_F_words"]["word_sum"][method]==v["words"]
    return dict(positions=dict(metadata),references=dict(groups),
                summary=summary,agrees_with_frozen_scores=True)


def aggregate(rows):
    """Compute estimates and all quantiles from independent dialogue sums."""
    import numpy as np
    groups = defaultdict(list)
    n = len(rows)
    for item in rows:
        groups[item[0]].append(item)
    bucket = {}
    for i,method in enumerate(io.METHODS):
        cols = [[row[4][i][j] for row in rows] for j in range(5)]
        f = sum(r[3][i][0] for r in rows)
        em = sum(int(r[3][i][1]) for r in rows)
        bucket[method] = dict(hits=sum(r[1][i] for r in rows),words=sum(r[2][i] for r in rows),
            F1=round(100*f/n,6),EM=round(100*em/n,6),EM_count=em,
            **dict(zip(("windows","questions_cut","input_tokens","empty","long_context"),map(sum,cols))))
    def delta(row):
        return [row[3][1][j]-row[3][other][j] for other in (0,2,3) for j in range(2)]
    columns = np.asarray([delta(row) for row in rows])
    bundle = np.array([[len(g),*map(sum,zip(*(delta(row) for row in g)))]
                       for d,g in sorted(groups.items())],dtype=float)
    k = len(bundle)
    rng = np.random.default_rng(20261216)
    chunks = []
    # Draw 200 whole-dialogue vectors per batch, using counts as independent weights.
    for _ in range(50):
        sample = rng.integers(0,k,(200,k))
        freq = np.bincount((sample+k*np.arange(200)[:,None]).ravel(),minlength=200*k).reshape(200,k)
        v = np.einsum("ij,jk->ik",freq,bundle)
        chunks.append(100*v[:,1:]/v[:,0:1])
    q = np.quantile(np.vstack(chunks),[.0125,.025,.975,.9875],axis=0)
    comparison = {}
    for group,other in enumerate((0,2,3)):
        check = {}
        for j,key in enumerate(("F1","EM")):
            c = 2*group+j
            x = columns[:,c]
            a,b,d,e = [round(float(m),6) for m in q[:,c]]
            check[key] = dict(delta=round(100*float(x.sum())/n,6),ci95=[b,d],ci975=[a,e],
                win=int((x>0).sum()),loss=int((x<0).sum()),tie=int((x==0).sum()))
        pieces = {"both":[],"new_only":[],"old_only":[],"neither":[]}
        for row,dif in zip(rows,columns[:,2*group],strict=True):
            label = ("neither","old_only","new_only","both")[2*row[1][1]+row[1][other]]
            pieces[label].append(float(dif))
        check["coverage"] = {label:dict(n=len(z),F1_contribution=round(100*sum(z)/n,6))
                             for label,z in pieces.items()}
        comparison["X.D minus "+io.METHODS[other]] = check
    return dict(n=n,dialogs=len(groups),models=bucket,paired=comparison,
                confirm_lower_positive=comparison["X.D minus O.D"]["F1"]["ci975"][0]>0)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    ap = argparse.ArgumentParser()
    ap.add_argument("--record",action="store_true")
    args = ap.parse_args()
    report = io.completed()
    dest = HERE/"audit.json"
    if args.record and dest.exists():
        raise FileExistsError("Refusing to overwrite an earlier audit")
    tokenizer = Tokenizer()
    results = {}
    for tag in io.TAGS:
        checked = inspect(tag,report,tokenizer)
        checked.pop("summary")
        results[tag] = checked
        print("PASS",tag,checked,flush=True)
        tokenizer.offsets.cache_clear()
    assert io.completed()==report
    out = dict(reader_sha256=io.digest(io.READER/"results.json",True),datasets=results,
        scripts={n:io.digest(HERE/n,True) for n in ("independent.py","verify.py")})
    if args.record:
        with dest.open("xb") as f:
            f.write((json.dumps(out,indent=2)+"\n").encode())
    else:
        assert json.loads(dest.read_bytes())==out
    print("PASS all locked answer statistics")


if __name__=="__main__":
    main()
