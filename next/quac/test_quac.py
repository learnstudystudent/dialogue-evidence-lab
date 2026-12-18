"""Small offline invariants for the prespecified retrieval pipeline."""
import math
import unittest

import numpy as np

from run import Index, intervals, split, top, visible_stream


class LocalChecks(unittest.TestCase):
    def test_boundaries(self):
        s = '  Dr. Avery said "Yes!"  U.S. sales grew.  Tail'
        parts = lambda flag: [s[i:j] for i,j in split(s, flag)]
        self.assertEqual(parts(False), ["Dr.", 'Avery said "Yes!"', "U.S.", "sales grew.", "Tail"])
        self.assertEqual(parts(True), ['Dr. Avery said "Yes!"', "U.S. sales grew.", "Tail"])

    def test_localization(self):
        text = "A. B. A.  B."
        index = Index([(text, "", "", [])], False)
        loc, state = index.locate(text, {"text":" A.  B.", "answer_start":5})
        self.assertEqual(state, "located")
        self.assertEqual(loc, (frozenset([2,3]), (6,12)))
        self.assertEqual(index.locate(text, {"text":"A.", "answer_start":1})[1], "bad_offset")
        self.assertEqual(index.locate(text, {"text":"CANNOTANSWER", "answer_start":0})[1],
                         "unanswerable")

    def test_bm25_and_dedup(self):
        text = "one one. two."
        index = Index([(text,"Z","",[]), (text,"A","",[])], False)
        self.assertEqual(index.n, 2)
        self.assertTrue(np.all(index.score("z") == 0))
        expected = math.log(2) * (2.2 * 2) / (2 + 1.2 * (.25 + .75 * 3/2.5))
        np.testing.assert_allclose(index.score("one One"), [expected,0])

    def test_stable_top(self):
        rng = np.random.default_rng(42)
        for n in (1,20,21,125):
            scores = rng.integers(4, size=n) + 1e-12 * rng.random(n)
            self.assertEqual(top(scores), sorted(range(n), key=lambda i: -round(scores[i],10))[:20])

    def test_history_access(self):
        class NoAnswerYet(dict):
            def __getitem__(self, field):
                if field != "question":
                    raise AssertionError("Current answer or metadata entered the current ranking.")
                return super().__getitem__(field)
        s = " ".join(f"word{i}." for i in range(25))
        index = Index([(s,"","",[])], False)
        qa = [{"question":"word3", "orig_answer":{"text":"word11"}},
              NoAnswerYet(question="word7")]
        ranks = index.rankings(visible_stream(qa))
        self.assertEqual(next(ranks)[0][0], 3)
        a,b = next(ranks)
        self.assertEqual(a[0], 7)
        self.assertEqual(b[:3], [7,11,3])

    def test_window_boundaries_and_budget(self):
        s = " ".join(("long " * (i % 3) + f"word{i}.") for i in range(20))
        index = Index([("Start.", "A","",[]), (s,"B","",[])], False)
        rank = [0, 10, 15, 19] + [i for i in range(21) if i not in (0,10,15,19)][:16]
        windows, costs = index.windows(rank)
        self.assertEqual(windows[2], {0,10,11,12,15,16,17,19,20,1})
        self.assertEqual(windows[1], {0,10,9,11,15,14,16,19,18,20})
        self.assertLessEqual(costs[-1], costs[1])
        self.assertTrue(windows[-1] <= windows[2])

    def test_whole_clusters(self):
        observed = intervals([3,3,6], np.array([[1],[1],[-1]]), 250)
        self.assertEqual(observed.tolist(), [[-100.,100.]])
        observed = intervals([3,3,3], np.array([[1],[1],[-1]]), 250)
        np.testing.assert_allclose(observed, [[100/3, 100/3]])


if __name__ == "__main__":
    unittest.main()
