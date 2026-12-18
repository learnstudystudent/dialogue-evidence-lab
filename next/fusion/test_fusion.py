"""Synthetic leakage, feature parity, anchor expansion and packing checks. No model or data."""
from itertools import product
import unittest

import numpy as np

from features import Context
from fusion_data import md
from packing import compare, marginals, objective


def toy():
    rows=[(("domain",f"doc{d}",str(j)),(j,j+1,str(j)),f"title {d}",f"body{j} entry {d}")
          for d in range(8) for j in range(13)]
    return md.Index(rows)


class FusionTests(unittest.TestCase):
    def test_original_feature_equivalence(self):
        index=toy()
        original=md.Context(index)
        expanded=Context(index)
        rng=np.random.default_rng(2718)
        for user,text in [(True,"entry 3"),(False,"body2"),(True,"body7"),(True,"body4 title")]:
            if user:
                expanded.supply_semantic_queries(rng.random(index.n),rng.random(index.n))
            reference=original.add(user,text)
            actual=expanded.add(user,text)
            if user:
                sparse,dense=actual
                for key in ("ids","rows","run"):
                    np.testing.assert_array_equal(reference[key],sparse[key])
                np.testing.assert_allclose(reference["x"],sparse["x"][:,:79],rtol=1e-6,atol=1e-6)
                self.assertEqual(dense["selected"],reference["selected"])
                self.assertEqual(dense["cap"],reference["cap"])
                self.assertTrue(set(sparse["ids"])<=set(dense["ids"]))
                self.assertEqual(dense["x"].shape[1],113)
            else:
                self.assertIsNone(actual)

    def test_new_anchor_and_no_cross_doc_groups(self):
        index=toy()
        c=Context(index)
        score=np.arange(index.n,dtype=float)
        c.supply_semantic_queries(score,score)
        sparse,wide=c.add(True,"nonexistent")
        self.assertNotIn(index.n-1,sparse["ids"])
        self.assertIn(index.n-1,wide["ids"])
        for view in (sparse,wide):
            for i,j in view["rows"]:
                cells=view["ids"][i:j+1]
                self.assertLessEqual(len(cells),3)
                self.assertEqual(len(set(index.doc[cells])),1)
                self.assertTrue((np.diff(index.pos[cells])==1).all())

    def test_no_invisible_input(self):
        index=toy()
        ctx=Context(index)
        with self.assertRaises(ValueError):
            ctx.supply_semantic_queries(np.zeros(index.n-1),np.zeros(index.n))
        ctx.supply_semantic_queries(np.zeros(index.n),np.ones(index.n))
        _,decision=ctx.add(True,"entry")
        snapshot=decision["x"].copy()
        ctx.add(False,"future reply")
        np.testing.assert_array_equal(snapshot,decision["x"])

    def test_exact_small_decisions(self):
        rng=np.random.default_rng(123)
        for _ in range(30):
            n=7
            w=rng.integers(0,40,(n,3))
            w[0,1:]=0
            w[1,2]=0
            w[4,1:]=0
            w[5,2]=0
            item=rng.integers(0,40,n)
            cost=rng.integers(0,6,n)
            k,budget=int(rng.integers(1,n+1)),int(rng.integers(0,15))
            masks=compare(w,item,cost,k,budget)
            values=[]
            for bits in product((False,True),repeat=n):
                chosen=np.array(bits)
                if chosen.sum()>k or cost[chosen].sum()>budget:
                    continue
                total=sum(int(w[i,j]) for i in range(n) for j in range(3)
                          if j<=i and all(chosen[i-j:i+1]))
                values.append((total,int(item[chosen].sum()),int(marginals(w)[chosen].sum())))
            self.assertEqual(tuple(np.max(values,axis=0)),(objective(w,masks["D"]),
                             int(item[masks["I"]].sum()),int(marginals(w)[masks["M"]].sum())))


if __name__=="__main__":
    unittest.main()
