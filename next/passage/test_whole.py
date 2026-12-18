"""Independent packing and paragraph-boundary controls, no local models required."""
from __future__ import annotations
from itertools import product
import unittest
import numpy as np
from bids import inputs,Active,prior,Bids,NEW,ft,state,ParagraphExpansion
from whole import pack


def brute(s,w,v,k,B):
    n=len(s)
    best=(0,0,0,0)
    for m in product((0,1),repeat=n):
        a,b=sum(i*x for i,x in zip(s,m)),sum(i*x for i,x in zip(w,m))
        if a>k or B is not None and b>B:
            continue
        score=sum(i*x for i,x in zip(v,m))
        best=max(best,(score,-a,-b,-sum(int(x)<<j for j,x in enumerate(m))))
    return [i for i in range(n) if ((-best[-1])>>i)&1],best[0]


def sparse(s,w,v,k,B):
    d={(0,0):(0,0)}
    for j,(a,b,f) in enumerate(zip(s,w,v)):
        for (i,r),(g,m) in tuple(d.items()):
            key=i+int(a),r+int(b)
            if key[0]<=k and (B is None or key[1]<=B):
                d[key]=max(d.get(key,(-1,0)),(g+int(f),m-(1<<j)))
    hi,_,_,m=max((g,-i,-r,m) for (i,r),(g,m) in d.items())
    return [j for j in range(len(s)) if ((-m)>>j)&1],hi


class ProxyTree:
    def __init__(self,cols):
        self.cols=cols
    def score(self,a):
        assert a.shape[1]==self.cols
        return np.rint(5+7*a[:,0]+a[:,1]*3+a[:,5]).astype(np.int64)


def build():
    rng=np.random.default_rng(974)
    source={f"A:{i+1}":("A",("Example title. "*(1+i%13)).strip()) for i in range(43)}
    docs,entries=inputs.sentence_rows(source)
    lib=Active(docs,entries,{d:1 for d in docs},rng.normal(size=(len(entries),12)),1)
    texts=["Example title","Answer","Title"]
    lookup={x:rng.normal(size=12) for x in texts}
    trees=[[ProxyTree(k),ProxyTree(k)] for k in (79,113)]
    return lib,texts,lookup,trees


class Verify(unittest.TestCase):
    def test_small(self):
        rng=np.random.default_rng(9206)
        for n in range(1,10):
            for j in range(40):
                s=rng.integers(1,14,size=n)
                w=rng.integers(0,10,size=n)
                v=rng.integers(0,9,size=n)
                k=int(rng.integers(0,11))
                for B in (None,int(rng.integers(0,39))):
                    self.assertEqual(pack(s,w,v,B,k),brute(s,w,v,k,B))

    def test_large_and_tied(self):
        rng=np.random.default_rng(192)
        for n in (53,85,207,420):
            for _ in range(10):
                s=rng.integers(1,4,size=n)
                w=rng.integers(0,5,size=n)
                v=rng.integers(0,5,size=n)
                for B in (None,0,7):
                    self.assertEqual(pack(s,w,v,B),sparse(s,w,v,10,B))

    def test_tie_word_order(self):
        self.assertEqual(pack([1,1,1],[2,1,1],[5,5,5],None,1),([1],5))
        self.assertEqual(pack([3,1,1],[0,2,2],[7,3,4],4,3),([1,2],7))
        with self.assertRaises(ValueError):
            pack([0,1],[1,1],[1,2],None)

    def test_original_and_whole(self):
        lib,texts,lookup,trees=build()
        expected=prior.decode(lib,prior.feature_sets(lib,texts,lookup),trees)
        got,(nc,diff)=Bids(lib).score(texts,lookup,trees)
        self.assertTrue(nc and diff==0)
        for (actions,costs,row),ref in zip(got,expected):
            self.assertEqual(row,ref)
            for m in NEW:
                x=actions[m]
                self.assertTrue(len(x)<=10)
                ids={pid for pid,j in x}
                self.assertEqual(x,frozenset(lib.keys[i] for pid in ids for i in lib.number[pid]))
                self.assertEqual(costs[m],sum(lib.index.words[i] for pid in ids for i in lib.number[pid]))
                self.assertTrue(row.limit is None or costs[m]<=row.limit)

    def test_block_consistency(self):
        lib,texts,lookup,trees=build()
        s,a,qlen=state(lib,texts,lookup)
        raw=s.predict(a,qlen)[1]
        eligible={int(d) for d in lib.index.doc[raw["ids"]] if lib.index.sizes[d]<=10}
        def expand(ids):
            s.index=ParagraphExpansion(lib.index,ids)
            full=s.predict(a,qlen)[1]
            return {tuple(full["ids"][[i,j]]):row for (i,j),row in zip(full["rows"],full["x"])}
        together=expand(eligible)
        by={}
        for d in eligible:
            by.update(expand({d}))
        self.assertEqual(set(by),set(together))
        for k,v in by.items():
            np.testing.assert_allclose(v,together[k],atol=1.e-6,rtol=1.e-6)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    unittest.main(verbosity=2)
