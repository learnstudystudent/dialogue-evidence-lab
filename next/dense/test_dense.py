"""Offline deterministic unit checks. No data or model downloads required."""
import unittest

import numpy as np

from dense_eval import BASE,NAMES,POS,bootstrap,decisions
from dense_rank import CENTER_NAMES,rank_one,ranks_and_contributions
from vectors import md,query_vectors,visible_queries


class LocalTests(unittest.TestCase):
    def test_prefixes(self):
        stream=[[("user","one"),("agent","two"),("user","three"),("agent","future")],
                [("user","four")]]
        q=visible_queries(stream)
        self.assertNotIn("future",q.utterances)
        self.assertEqual(q.concatenations[1],"user: one\nagent: two\nuser: three")
        self.assertEqual(q.prefixes,[(0,0,(0,)),(0,2,(0,1,2)),(1,0,(3,))])
        vec=query_vectors(q,{"utterances":np.eye(4),"concatenations":np.ones((3,4))})
        np.testing.assert_allclose(vec["E.B"][1],[.25,.5,1,0])
        np.testing.assert_allclose(vec["E.B"][2],[0,0,0,1])

    def test_rank_ties_and_full_rrf(self):
        s=np.zeros(40)
        s[35]=2
        s[3]=1e-12
        ids,weights=ranks_and_contributions(s)
        self.assertEqual(ids.tolist(),[35]+list(range(19)))
        self.assertAlmostEqual(weights[39],.01)
        a=np.arange(40,dtype=float)
        scores=dict(zip(CENTER_NAMES[:5],(s,a,s,a[::-1],s)))
        ids,vals=rank_one(scores)
        self.assertEqual(ids[6,0],0)
        self.assertEqual(ids[6,1],39)
        self.assertAlmostEqual(vals[6,0],1/61+1/100)

    def test_budgets(self):
        entries=[(("domain",str(d),str(i)),(i,i+1,str(i)),"title","word "*(1+i%5))
                 for d in range(3) for i in range(10)]
        index=md.Index(entries)
        ranking=[9,10,19,20]+[i for i in range(30) if i not in (9,10,19,20)][:16]
        selections,costs=decisions(index,np.array([[ranking]*len(CENTER_NAMES)]))
        self.assertEqual(selections[0,POS[BASE],:4].tolist(),[9,10,11,12])
        self.assertTrue((costs[0,len(NAMES):]<=costs[0,POS[BASE]]).all())

    def test_cluster_resampling(self):
        observed=bootstrap(np.array([[1,-1],[1,-1],[-1,1]]),np.array([0,0,0]))
        np.testing.assert_allclose(observed,[[100/3,100/3],[-100/3,-100/3]],atol=1e-6)


if __name__=="__main__":
    unittest.main()
