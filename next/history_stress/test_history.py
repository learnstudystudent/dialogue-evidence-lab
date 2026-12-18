"""No model, external data or network needed."""
import unittest
from types import SimpleNamespace
import numpy as np
import stress_history as trial


class Guard(dict):
    def __getitem__(self,key):
        if key!="role" and (key!="utterance" or self["role"]!="user"):
            raise AssertionError("unexpected read of a hidden field")
        return super().__getitem__(key)


class Scores:
    def __init__(self,values):
        self.values = np.array(values,dtype=np.int64)
    def score(self,x):
        assert len(x)==len(self.values)
        return self.values


class Check(unittest.TestCase):
    def test_redaction(self):
        tests = [Guard(role="agent"),Guard(role="user",utterance="What now?"),
                 Guard(role="agent"),Guard(role="agent"),Guard(role="user",utterance="And then?")]
        self.assertEqual(trial.redact(tests),(None,"What now?",None,None,"And then?"))

    def test_blank_ties(self):
        for v in [np.zeros(25),np.r_[np.ones(3),np.zeros(22)],np.arange(25,dtype=float)]:
            self.assertEqual(trial.rank_with_blank(v),trial.md.rank(v))

    def test_turn_clock(self):
        idx = trial.md.Index([(("d",j),j,"","Alpha "+str(j)) for j in range(24)])
        ctx = trial.md.Context(idx)
        ctx.add(True,"3")
        ctx.add(False,"")
        pred = ctx.add(True,"5")
        np.testing.assert_allclose(ctx.b,.25*idx.score("3")+idx.score("5"),rtol=0,atol=1e-12)
        self.assertEqual(ctx.round,3)
        self.assertEqual(ctx.rlen,0)
        self.assertFalse(ctx.r.any())
        f = idx.expand(trial.md.rank(ctx.b),(0,1,2))
        self.assertEqual(sum(idx.words[j] for j in f),pred["cap"])

    def test_feedback_uses_only_selected_group(self):
        idx = SimpleNamespace(words=np.array([1,1,8]),pos=np.arange(3),doc=np.zeros(3,dtype=int))
        p = dict(ids=np.arange(3),run=np.array([1,2,3]),x=np.zeros((6,113)),cap=10,
                 rows=np.array([[0,0],[1,1],[0,1],[2,2],[1,2],[0,2]]))
        # The highest raw score is for the whole triple; item 2 cannot fit.
        selected,feedback = trial.answer(p,idx,Scores([1,2,4,6,7,8]),2,"O")
        self.assertEqual(selected,((0,1,2),(0,1),(0,1,2)))
        self.assertEqual(feedback,(0,1))
        _,feedback = trial.answer(p,idx,Scores([6,6,6,6,6,6]),2,"X")
        self.assertEqual(feedback,(0,))
        _,feedback = trial.answer(p,idx,Scores([1]*6),0,"O")
        self.assertEqual(feedback,())


if __name__=="__main__":
    unittest.main()
