"""Adversarial fixtures, no reader cache, learned model, corpus or GPU."""
from fractions import Fraction as Q
import itertools
from pathlib import Path
import random
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import verify_risk as vr
import bounds as b


def brute(table,bonus,cost,limit,k=10):
    best=Q(0)
    for flags in itertools.product((False,True),repeat=len(table)):
        if sum(flags)>k or sum(c for c,x in zip(cost,flags) if x)>limit:
            continue
        z=Q(0)
        for end,included in enumerate(flags):
            if not included:
                continue
            for d in range(min(end,2)+1):
                if all(flags[end-d:end+1]):
                    z += table[end][d]
            if not (end>0 and flags[end-1]) and not (end+1<len(flags) and flags[end+1]):
                z += bonus[end]
        best=max(best,z)
    return best


class Risk(unittest.TestCase):
    def test_strict_probabilities(self):
        self.assertEqual(vr.probability([["2/3",[0]],["1/3",[1]]]),[Q(2,3),Q(1,3)])
        for invalid in ([],[["1/3",[1]],["1/3",[2]]],[["2/3",[1]],["1/3",[1]]],
                [["0",[]],["1",[0]]],[["-1",[1]],["2",[2]]],[["2/2",[1]]]):
            with self.assertRaises(AssertionError):
                vr.probability(invalid)

    def test_expected_answer_fraction(self):
        refs = ["tape tape light","map"]
        a = vr.outcomes("tape",refs,[0],{frozenset((0,1))},[7,2])
        b0 = vr.outcomes("map",refs,[0,1],{frozenset((0,1))},[7,2])
        self.assertEqual(vr.weighted([Q(3,4),Q(1,4)],[a,b0]),(Q(5,8),Q(1,4),Q(1,4),Q(15,2)))
        self.assertEqual(vr.outcomes("",refs,[],{frozenset([1])},[7,2]),(0,0,0,0))

    def test_small_games(self):
        # Three overlapping unit-weight pairs. At most one sentence costs one unit.
        w = [[0,0,0],[0,1,0],[0,1,0],[0,1,0]]
        mix = [["1/2",[1]],["1/2",[2]]]
        entry = [[1],[1],mix]
        info = [3,1,1,"1/2",2]
        def verify(weights,proof=info):
            return b.check_game(w,[1]*4,[False,False,False,True],1,
                                 [[1],[1],weights],proof,mix,[1])
        self.assertEqual(verify(mix)["checked_exact_bounds"],1)
        with self.assertRaises(AssertionError):
            verify([["1/3",[1]],["2/3",[2]]])
        with self.assertRaises(AssertionError):
            verify(mix,[3,1,1,"1/3",2])
        with self.assertRaises(AssertionError):
            b.check_game(w,[1]*4,[False,True,False,True],1,entry,info,mix,[1])
        with self.assertRaises(AssertionError):
            b.check_game(w,[1]*4,[False,False,False,True],1,entry,info,mix,[1,2])

    def test_zero_total(self):
        data = b.check_game([[0,0,0]],[0],[True],0,[[],[],[["1",[]]]],[0,0,0,"0",0],[],[])
        self.assertEqual(data["zero_mass"],1)

    def test_budget_dynamic_program(self):
        rng = random.Random(20261216)
        for n in range(1,9):
            for rep in range(12):
                prices = [rng.randint(0,3) for _ in range(n)]
                table = [[rng.randint(0,4) if i>=j else 0 for j in range(3)] for i in range(n)]
                fees = [Q(rng.randint(0,4),rng.randint(1,9)) for i in range(n)]
                if rep==0:
                    fees[-1]=Q(1,2**84-13)
                budget,k = rng.randrange(9),rng.randrange(1,n+1)
                self.assertEqual(brute(table,fees,prices,budget,k),b.value(table,fees,prices,budget,k))

    def test_margins(self):
        # Swap middle singleton and triple for two adjacent pairs.
        x = [[0,0,0],[3,0,0],[0,0,3]]
        self.assertEqual(b.canonical(x,[False,False,True]),([[0,0,0],[0,3,0],[0,3,0]],[0,3,0]))


if __name__=="__main__":
    unittest.main()
