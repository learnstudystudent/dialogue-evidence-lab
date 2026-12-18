"""Compact, checked metadata for an export of binary evidence judgments.

All IDs are nonempty strings. Every group and every query universe is nonempty.
An export is tied to the exact query/document mapping by SHA-256. The final
digest detects corruption. It does not authenticate an untrusted sender.

python -B sidecar.py demo
python -B sidecar.py encode groups.json metadata.bin --scheme auto
python -B sidecar.py compare metadata.bin rankings.json --cutoff 10
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from functools import lru_cache
import json
from pathlib import Path
from markers import Marker
from principal import Principal, minima

SCHEMES=("required","sufficient","exact","indexed","principal","hybrid")
LOSSLESS=("exact","indexed","hybrid")
MAGIC=b"EG01"


def require(ok,reason):
    if not ok:
        raise ValueError(reason)


def names(seq):
    require(type(seq) in (list,tuple,set,frozenset) and
            all(type(t) is str and t for t in seq),"nonempty string IDs in an array required")
    require(len(seq)==len(set(seq)),"duplicate ID")
    return tuple(sorted(seq))


def canonical(union):
    require(type(union) is dict and union,"nonempty query mapping required")
    queries=names(list(union))
    rows={q:names(union[q]) for q in queries}
    require(all(rows.values()),"empty page universe")
    raw=json.dumps(rows,ensure_ascii=False,separators=(",",":")).encode()
    return rows,sha256(raw).digest()


def number(k):
    """Unsigned little-endian base-128."""
    result=bytearray()
    while k>=128:
        result.append((k & 127)|128)
        k>>=7
    result.append(k)
    return result


def bits(flags):
    buf=bytearray((len(flags)+7)//8)
    for idx,f in enumerate(flags):
        if f:
            buf[idx//8]|=1<<(idx%8)
    return bytes(buf)


@lru_cache(None)
def catalog(n):
    """All possible minimal hit families for at most four known items.

    Each nonempty antichain of nonzero masks is a possible hit predicate.
    Add U to restore coverage only if needed, without changing this predicate.
    """
    require(1<=n<=4,"unknown catalog size")
    sets=[()]
    for m in range(1,1<<n):
        sets.extend([x+(m,) for x in sets if all((m&j)!=j for j in x)])
    return tuple(sorted(sets[1:]))


def encode(groups,scheme="auto"):
    if scheme=="auto":
        return min((encode(groups,k) for k in LOSSLESS),key=len)
    require(scheme in SCHEMES,"unsupported scheme")
    require(type(groups) is dict and groups,"nonempty query mapping required")
    f={}
    for q,rows in groups.items():
        require(isinstance(rows,(list,tuple,set,frozenset)) and rows,"need one or more groups")
        f[q]=frozenset(frozenset(names(g)) for g in rows)
        require(all(f[q]),"no empty group")
    union,digest=canonical({q:frozenset.union(*v) for q,v in f.items()})
    flags=[]
    payload=bytearray()
    for q,items in union.items():
        if len(items)==1:
            continue
        rows=f[q]
        if scheme in ("principal","hybrid"):
            g=Principal.encode(rows).group
            flags.extend(x in g for x in items)
            if scheme=="principal" or g or len(items)==2:
                continue
        if scheme in LOSSLESS:
            # No annotator IDs or redundant rows, just the hit predicate.
            lookup={v:i for i,v in enumerate(items)}
            masks=sorted(sum(1<<lookup[p] for p in g) for g in minima(rows))
            if scheme=="indexed" and len(items)<=4:
                choices=catalog(len(items))
                idx=choices.index(tuple(masks))
                flags.extend(idx>>j&1 for j in range((len(choices)-1).bit_length()))
            else:
                payload.extend(number(len(masks)))
                for mask in masks:
                    payload.extend(number(mask))
        else:
            mark=Marker.encode(rows,scheme)
            flags.extend(x in mark.marked for x in items)
    # Packed bit section precedes any explicit group lists.
    payload=bits(flags)+bytes(payload)
    block=MAGIC+bytes([SCHEMES.index(scheme)])+digest+bytes(payload)
    return block+sha256(block).digest()


@dataclass(frozen=True)
class Exact:
    family: tuple

    def single(self,items):
        hit=int(any(g<=items for g in self.family))
        return hit,hit

    def paired(self,a,b):
        d=self.single(a)[0]-self.single(b)[0]
        return d,d


def decode(blob,union):
    rows,digest=canonical(union)
    require(type(blob) is bytes and len(blob)>=69 and blob[:4]==MAGIC,"bad metadata version")
    require(sha256(blob[:-32]).digest()==blob[-32:],"damaged metadata")
    require(blob[5:37]==digest,"query or document IDs do not match")
    require(blob[4]<len(SCHEMES),"unknown scheme")
    scheme=SCHEMES[blob[4]]
    payload=blob[37:-32]
    cur=0
    def integer():
        nonlocal cur
        start=cur
        v=0
        while cur<len(payload):
            x=payload[cur]
            v|=(x&127)<<(7*(cur-start))
            cur+=1
            if x<128:
                require(payload[start:cur]==number(v),"noncanonical number")
                return v
        raise ValueError("truncated metadata")
    n=0
    if scheme=="indexed":
        n=sum((len(catalog(len(items)))-1).bit_length() for items in rows.values() if 1<len(items)<=4)
    elif scheme not in LOSSLESS or scheme=="hybrid":
        n=sum(len(items) for items in rows.values() if len(items)>1)
    if n:
        cur=(n+7)//8
        require(len(payload)>=cur,"truncated bit vector")
        if n%8:
            require(payload[cur-1]>>(n%8)==0,"nonzero padding")
    if scheme not in LOSSLESS:
        require(len(payload)==cur,"wrong bit length")
    bitpos=0
    solvers={}
    for q,items in rows.items():
        if len(items)==1:
            solvers[q]=Exact((frozenset(items),))
            continue
        if scheme in ("principal","hybrid"):
            grp=frozenset(t for j,t in enumerate(items) if (payload[(bitpos+j)//8]>>((bitpos+j)%8))&1)
            bitpos+=len(items)
            if scheme=="principal" or grp or len(items)==2:
                solvers[q]=Principal(frozenset(items),grp)
                continue
        if scheme in LOSSLESS:
            if scheme=="indexed" and len(items)<=4:
                choices=catalog(len(items))
                w=(len(choices)-1).bit_length()
                idx=sum(((payload[(bitpos+j)//8]>>((bitpos+j)%8))&1)<<j for j in range(w))
                require(idx<len(choices),"invalid catalog index")
                masks=choices[idx]
                bitpos+=w
            else:
                count=integer()
                require(0<count<=len(payload)-cur,"invalid mask count")
                require(scheme!="hybrid" or count>=2,"invalid refinement")
                masks=[integer() for _ in range(count)]
                require(all(0<m and m.bit_length()<=len(items) for m in masks)
                        and masks==sorted(set(masks)),"invalid mask")
                require(all((m&j)!=m for i,m in enumerate(masks) for j in masks[i+1:]),
                        "redundant mask")
            solvers[q]=Exact(tuple(frozenset(t for j,t in enumerate(items) if m>>j&1) for m in masks))
        else:
            marks=frozenset(t for j,t in enumerate(items) if (payload[(bitpos+j)//8]>>((bitpos+j)%8))&1)
            bitpos+=len(items)
            solvers[q]=Marker(frozenset(items),marks,scheme)
    require(cur==len(payload) and bitpos==n,"unexpected trailing bytes")
    return solvers


def compare(blob,spec,k):
    require(type(k) is int and k>=1,"expected positive integer cutoff")
    require(type(spec) is dict and set(spec)=={"universe","left","right"},"expected universe, left, right")
    solvers=decode(blob,spec["universe"])
    require(all(isinstance(spec[m],dict) and spec[m].keys()==solvers.keys()
                for m in ("left","right")),"query IDs differ")
    total=Counter()
    for q,solver in solvers.items():
        ranks=[spec[m][q] for m in ("left","right")]
        for r in ranks:
            require(type(r) is list,"expected ordered array")
            names(r)
        x,y=[frozenset(r[:k]) for r in ranks]
        lo,hi=solver.paired(x,y)
        total.update(queries=1,lower=lo,upper=hi,variable=int(lo!=hi))
    total["verdict"]=("left" if total["lower"]>0 else "right" if total["upper"]<0
                     else "equal" if total["upper"]==total["lower"]==0 else "undetermined")
    return dict(total)


def read_json(p):
    def unique(pairs):
        d=dict(pairs)
        require(len(d)==len(pairs),"duplicate JSON key")
        return d
    return json.loads(p.read_bytes(),object_pairs_hook=unique)


def demo():
    g={"q1":[["a","b"],["a","c"]]}
    s={"universe":{"q1":["a","b","c"]},"left":{"q1":["a","b"]},"right":{"q1":["b","c"]}}
    return {method:compare(encode(g,method),s,2) for method in SCHEMES}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest="cmd",required=True)
    sub.add_parser("demo")
    enc=sub.add_parser("encode")
    enc.add_argument("groups",type=Path)
    enc.add_argument("output",type=Path)
    enc.add_argument("--scheme",choices=("auto",)+SCHEMES,default="auto")
    cmp=sub.add_parser("compare")
    cmp.add_argument("metadata",type=Path)
    cmp.add_argument("rankings",type=Path)
    cmp.add_argument("--cutoff",type=int,default=10)
    a=p.parse_args()
    try:
        if a.cmd=="demo":
            outcome=demo()
        elif a.cmd=="encode":
            binary=encode(read_json(a.groups),a.scheme)
            with a.output.open("xb") as stream:
                stream.write(binary)
            outcome=dict(bytes=len(binary),scheme=SCHEMES[binary[4]])
        else:
            outcome=compare(a.metadata.read_bytes(),read_json(a.rankings),a.cutoff)
        print(json.dumps(outcome,indent=2,ensure_ascii=False))
    except (OSError,ValueError) as error:
        p.error(str(error))
