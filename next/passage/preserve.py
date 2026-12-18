"""Offline whole-paragraph repair. No dependencies. All positions are one-based.

Each paragraph must contain a distinct id, nonnegative per-sentence word costs,
the complete candidate and selected position lists, and one nonnegative integer
utility score. See example.json. The caller supplies natural paragraph boundaries.
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import sys


def natural(n,name):
    if type(n) is not int or n<0:
        raise ValueError(name+" must be a nonnegative integer")
    return n


def positions(xs,n):
    if (type(xs) is not list or any(type(x) is not int or not 1<=x<=n for x in xs)
            or len(set(xs))!=len(xs)):
        raise ValueError("candidate and selected lists must contain distinct indices in 1..length")
    return frozenset(xs)


def sparse(items,k,cap):
    """Maximize additive scores; on equality prefer fewer sentences, words, earlier keys.

    items are (positive length, nonnegative word cost, nonnegative score).
    Each is used at most once. Keeping the least bit mask on a tie skips later items.
    """
    state={(0,0):(0,0)}
    for j,(a,b,u) in enumerate(items):
        if not u or a>k or (cap is not None and b>cap):
            continue
        for (s,w),(v,neg) in tuple(state.items()):
            step=s+a,w+b
            if step[0]<=k and (cap is None or step[1]<=cap):
                candidate=v+u,neg-(1<<j)
                if candidate>state.get(step,(-1,0)):
                    state[step]=candidate
    score,ns,nw,mask=max((v,-s,-w,m) for (s,w),(v,m) in state.items())
    return [j for j in range(len(items)) if (-mask)>>j&1],score,-ns,-nw


def solve(rows,k,cap,*,supplement=False,keep=True):
    """Internal API. rows are (size, words, score, all_candidate, all_chosen)."""
    locked=[j for j,(_,_,_,_,old) in enumerate(rows) if keep and old]
    movable=[j for j,(_,_,_,complete,old) in enumerate(rows)
             if (supplement or complete) and not (old and keep)]
    length=sum(rows[j][0] for j in locked)
    words=sum(rows[j][1] for j in locked)
    room=k-length
    money=None if cap is None else cap-words
    if room<0 or (money is not None and money<0):
        raise ValueError("insufficient budget to preserve every complete paragraph")
    extra,benefit,ns,nw=sparse([rows[j][:3] for j in movable],room,money)
    selected=sorted(locked+[movable[i] for i in extra])
    value=benefit+sum(rows[j][2] for j in locked)
    return selected,value,length+ns,words+nw


def repair(record,*,supplement=False,limits=False):
    """Return only complete paragraphs while protecting all old complete paragraphs.

    Omitting limits preserves *actual* prior word and sentence use as upper bounds.
    Using limits=True requires explicit max_sentences and max_words, the latter may
    be None. Supplementing can add positions outside the original candidate pool,
    but only inside original paragraphs touched by at least one candidate sentence.
    """
    if not isinstance(record,dict) or "paragraphs" not in record or type(record["paragraphs"]) is not list:
        raise ValueError("expected an object with a paragraphs array")
    allowed={"paragraphs","max_sentences","max_words"}
    if set(record)-allowed:
        raise ValueError("unknown JSON fields")
    seen=set()
    rows=[]
    names=[]
    original=[]
    total_s=total_w=0
    for item in record["paragraphs"]:
        if type(item) is not dict or set(item)!={"id","words","candidate","selected","score"}:
            raise ValueError("expected id, words, candidate, selected, score in every paragraph")
        name=item["id"]
        if type(name) is not str or not name.strip() or name in seen:
            raise ValueError("each id must be a distinct nonempty string")
        seen.add(name)
        words=item["words"]
        if type(words) is not list or not words:
            raise ValueError("words must list the costs of *all* sentences in a paragraph")
        n=len(words)
        total=sum(natural(x,"word cost") for x in words)
        score=natural(item["score"],"score")
        available=positions(item["candidate"],n)
        chosen=positions(item["selected"],n)
        if not chosen<=available:
            raise ValueError("selected positions must be a subset of candidate positions")
        if not available:
            continue
        total_s+=len(chosen)
        total_w+=sum(words[i-1] for i in chosen)
        rows.append((n,total,score,len(available)==n,len(chosen)==n))
        names.append(name)
        original.append(available)
    if limits:
        if not {"max_sentences","max_words"}<=set(record):
            raise ValueError("explicit limit mode requires max_sentences and max_words")
        k=natural(record["max_sentences"],"max_sentences")
        b=record["max_words"]
        if b is not None:
            natural(b,"max_words")
    else:
        k,b=total_s,total_w
    ix,value,final_s,final_w=solve(rows,k,b,supplement=supplement)
    anchors=[names[j] for j,r in enumerate(rows) if r[4]]
    selected=[names[j] for j in ix]
    extra=sum(rows[j][0]-len(original[j]) for j in ix)
    if (not set(anchors)<=set(selected) or final_s>k or (b is not None and final_w>b)
            or (not supplement and extra)):
        raise RuntimeError("invalid protection or cost certificate")
    return dict(index_origin=1,scope="only evidence sets made of complete declared paragraphs",
        actual_cost_ceiling=not limits,supplement_allowed=bool(supplement),
        max_sentences=k,max_words=b,previous_sentences=total_s,previous_words=total_w,
        protected=anchors,chosen=selected,added=[names[j] for j in ix if not rows[j][4]],
        output=[dict(id=names[j],positions=list(range(1,rows[j][0]+1))) for j in ix],
        selected_sentences=final_s,selected_words=final_w,added_outside_candidates=extra,
        utility=value,whole_paragraphs_preserved=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path",nargs="?",default=str(Path(__file__).with_name("example.json")))
    parser.add_argument("--supplement",action="store_true")
    parser.add_argument("--limits",action="store_true")
    args=parser.parse_args()
    try:
        raw=sys.stdin.buffer.read() if args.path=="-" else Path(args.path).read_bytes()
        print(json.dumps(repair(json.loads(raw),supplement=args.supplement,limits=args.limits),indent=2))
    except (TypeError,ValueError,OSError) as exc:
        parser.error(str(exc))
