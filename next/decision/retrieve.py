"""CPU-only public-corpus retrieval. No training, target labels or domain hints in Context."""
from __future__ import annotations

import hashlib
from io import BytesIO
import json
from pathlib import Path
import re
from urllib.request import urlopen
from zipfile import ZipFile
from collections import Counter, defaultdict
from math import log1p
import numpy as np

HERE = Path(__file__).resolve().parent
CACHE = HERE / ".cache"
URL = "https://doc2dial.github.io/multidoc2dial/file/multidoc2dial.zip"
ARCHIVE = (6868509, "f0c034c249663d7b3cb08b19cf2cc2c3d101372485be982621d4711931a1ce00")
MEMBERS = {
    "doc": (46216321, "7205be05b7c260fd3c0eda4d98a4abddf7af66c364238f1be509aa139414012d"),
    "dial_train": (36362816, "c9a6ef2e0be22306429e0affa51c2ca164b2808a89a999e7756700170ed15d96"),
    "dial_validation": (6940151, "ce063938b53d96f6128275d76c0ba967a435e3d865d011aaeb6461c2538b2ce4"),
}
PATTERN = re.compile("[a-z0-9]+")
SEED = 20261216
BASE = {"B": ("B", (0,)), "W": ("B", (0,-1,1)), "F": ("B", (0,1,2)),
        "L": ("B", (0,-1,-2)), "B10": ("B", tuple(range(10))), "B5": ("B",tuple(range(5))),
        "R3": ("R", (0,1,2)), "R10": ("R", tuple(range(10)))}


def tokens(s):
    return PATTERN.findall(s.lower())


def verified(raw, key):
    if (len(raw), hashlib.sha256(raw).hexdigest()) != key:
        raise ValueError("unrecognized source")
    return raw


def data(key, download=False):
    name = f"multidoc2dial_{key}.json"
    for p in (CACHE / name, HERE.parents[1] / "frontiers/dialogue_history/.cache" / name):
        if p.is_file():
            return json.loads(verified(p.read_bytes(), MEMBERS[key]))
    if not download:
        raise FileNotFoundError("Pass --download to fetch the official MultiDoc2Dial archive")
    with urlopen(URL, timeout=90) as response:
        raw = verified(response.read(ARCHIVE[0]+1), ARCHIVE)
    CACHE.mkdir(exist_ok=True)
    with ZipFile(BytesIO(raw)) as z:
        for k in MEMBERS:
            f = f"multidoc2dial_{k}.json"
            info = z.getinfo("multidoc2dial/" + f)
            if info.file_size != MEMBERS[k][0]:
                raise ValueError("member size")
            b = verified(z.read(info), MEMBERS[k])
            if not (CACHE / f).exists():
                (CACHE / f).write_bytes(b)
    return data(key)


def md2d_entries(domains):
    """(global tie key, within-document order key, title, body)."""
    for domain, docs in domains.items():
        for doc, row in docs.items():
            for key, s in row["spans"].items():
                yield (domain,doc,key), (int(s["start_sp"]),int(s["end_sp"]),key), row["title"], s["text_sp"]


def rank(scores, k=20):
    # Include the whole rounded boundary before breaking ties by key.
    cutoff = np.partition(scores, -k)[-k]
    top = np.flatnonzero(scores >= cutoff-1e-9)
    return sorted(map(int,top), key=lambda x:(-round(float(scores[x]),10),x))[:k]


class Index:
    def __init__(self, entries):
        raw = sorted(entries)
        self.n = n = len(raw)
        self.keys = tuple(r[0] for r in raw)
        self.ids = dict(zip(self.keys,range(n)))
        assert len(self.ids) == n and n >= 20
        physical = sorted(range(n),key=lambda i:(self.keys[i][:-1],raw[i][1]))
        self.ordered = np.array(physical)
        self.order = np.argsort(self.ordered)
        self.doc = np.empty(n, np.int32)
        self.pos = np.empty(n, np.int32)
        self.words = np.zeros(n, np.int32)
        self.docs = []
        cur = None
        for i in physical:
            key = self.keys[i][:-1]
            if key != cur:
                self.docs.append([])
                cur = key
            self.doc[i] = len(self.docs)-1
            self.pos[i] = len(self.docs[-1])
            self.docs[-1].append(i)
        self.sizes = np.array([len(d) for d in self.docs])
        lengths = np.zeros(n,dtype=np.float64)
        posting = defaultdict(list)
        for i,(_,_,title,body) in enumerate(raw):
            words = tokens(body)
            self.words[i] = len(words)
            doc = tokens(title) + words
            lengths[i] = len(doc)
            for t,f in Counter(doc).items():
                posting[t].append((i,f))
        norm = 1.2 * (0.25 + 0.75*lengths/lengths.mean())
        self.weight = {}
        for t, rows in posting.items():
            ix,f = np.asarray(rows,dtype=np.int64).T
            f = f.astype(np.float64)
            idf = log1p((n-len(ix)+0.5)/(len(ix)+0.5))
            self.weight[t] = ix, idf*2.2*f/(f+norm[ix])

    def score(self, utterance):
        result = np.zeros(self.n, dtype=np.float64)
        for term in sorted(set(tokens(utterance))):
            if term in self.weight:
                idx,weight = self.weight[term]
                result[idx] += weight
        return result

    def offset(self, x, offsets):
        seq,p = self.docs[self.doc[x]], int(self.pos[x])
        for d in offsets:
            if 0 <= p+d < len(seq):
                yield seq[p+d]

    def expand(self, centers, offsets):
        seen = {}
        for c in centers:
            for x in self.offset(c, offsets):
                seen[x] = None
                if len(seen)==10:
                    return tuple(seen)
        raise AssertionError("too few centers")


def clip(row,cost,cap):
    out = []
    for i in row:
        if cost[i] <= cap:
            out.append(i)
            cap -= cost[i]
    return tuple(out)


class Context:
    """The only input is a stream of (is_user, text). No annotations."""
    def __init__(self,index):
        self.index = index
        self.b = np.zeros(index.n, dtype=np.float64)
        self.h = self.b.copy()
        self.r = self.b.copy()
        self.round = self.rlen = 0

    def add(self,is_user,utterance):
        a = self.index.score(utterance)
        self.round += 1
        self.b *= 0.5
        self.b += a
        self.h += a
        if not is_user:
            self.r = a
            self.rlen = len(tokens(utterance))
            return None
        return self.predict(a, len(tokens(utterance)))

    def predict(self,a,qlen):
        index = self.index
        scores = dict(A=a,B=self.b,R=self.r,H=self.h)
        tops = {k:rank(s) for k,s in scores.items()}
        baseline = {name:index.expand(tops[k],steps) for name,(k,steps) in BASE.items()}
        limit = sum(int(index.words[x]) for x in baseline["F"])
        selections = [row for row in baseline.values()] + [
            clip(row,index.words,limit) for row in baseline.values()]
        anchors = {x for k,n in (("A",5),("B",10),("R",5),("H",3)) for x in tops[k][:n]}
        pool = {x for c in anchors for x in index.offset(c,range(-2,7))}
        ids = np.asarray(sorted(pool,key=lambda i:index.order[i]),dtype=np.int32)
        # Number of valid consecutive items ending at each candidate, clipped at 3.
        order,doc,pos = index.order[ids],index.doc[ids],index.pos[ids]
        adj = (np.diff(order)==1) & (np.diff(doc)==0)
        prev = np.r_[False,adj]
        run = 1+prev.astype(np.int32)+(prev & np.r_[False,prev[:-1]])
        end = np.repeat(np.arange(len(ids),dtype=np.int32),run)
        width = np.arange(1,len(end)+1,dtype=np.int32)-np.repeat(run.cumsum()-run,run)
        start = end-width+1
        assert np.all((width>=1)&(width<=3)) and np.all(doc[start]==doc[end])
        left,right = ids[start],ids[end]
        p,q = pos[start],pos[end]
        size = index.sizes[doc[end]]
        leftpos,rightpos = order[start],order[end]
        # The only position features are relative to the document, selected group or peak.
        wc = index.words[ids]
        def total(v):
            cs = np.r_[0,np.cumsum(v)]
            return cs[end+1]-cs[start]
        features = [width,p,size-1-q,p/size,size,wc[start],wc[end],total(wc),
                    np.full(len(width),self.round),np.full(len(width),qlen),np.full(len(width),self.rlen)]
        nd = len(ids)
        neighbors = []
        for side,d in ((leftpos,-2),(leftpos,-1),(rightpos,1),(rightpos,2)):
            jj = index.ordered[(side+d).clip(0,index.n-1)]
            ok = ((p+d>=0) if d<0 else (q+d<size))
            neighbors.append((jj,ok))
        doc_top = np.unique(doc)
        for k,s in scores.items():
            top = tops[k]
            global_peak = s[top[0]]
            denom = max(1e-9, global_peak)
            v = s[ids]
            # Full-document maxima. Stable first peak in physical order.
            peaks = {}
            for d in doc_top:
                local = s[index.docs[d]]
                j = int(np.argmax(local))
                peaks[d] = (local[j],j)
            peak,peakpos = np.asarray([peaks[d] for d in doc]).T
            best = np.maximum(np.maximum(v[start],v[end]),v[(start+end)//2])
            ranks = {x:i for i,x in enumerate(top,1)}
            rv = np.array([ranks.get(int(i),21) for i in ids])
            near = np.minimum(np.minimum(rv[start],rv[end]),rv[(start+end)//2])
            features.extend([v[start],v[end],best,total(v)/width,best/denom,near,peak[end],
                             peak[end]/denom,p-peakpos[end],q-peakpos[end],peak[end]-best,
                             np.full(len(width),global_peak-s[top[1]]),
                             np.full(len(width),global_peak)])
            for jj,ok in neighbors:
                features.append(np.where(ok,s[jj]/denom,-1))
        x = np.column_stack(features).astype(np.float32)
        assert np.isfinite(x).all() and nd <= 207
        return dict(x=x, ids=ids, run=run, cap=limit, selected=selections,
                    rows=np.stack((start,end),axis=1).astype(np.int16))


def iter_prefixes(index,stream):
    state = Context(index)
    for i,(is_user,utterance) in enumerate(stream):
        decision = state.add(is_user,utterance)
        if decision is not None:
            yield i,decision
