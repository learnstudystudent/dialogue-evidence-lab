"""Small-instance audits without trained models, downloads, or private caches."""
from itertools import combinations_with_replacement, product
from collections import defaultdict
from pathlib import Path
from fractions import Fraction as F
import json
import unittest
from random import Random
import numpy as np
from scipy.optimize import linprog
from randomize import Endpoints, solve_mixed, optimize, validated, HERE, game
from example import compare


def feasible(cost,k,B):
    return [m for m in product([False,True],repeat=len(cost))
            if sum(m)<=k and sum(t for i,t in zip(m,cost) if i)<=B]


def brute_payoffs(tables,choices):
    # Literal coverage of every interval in every possible original table.
    raw = np.array([[sum(all(x[l:r+1]) for l,r in blocks) for x in choices] for blocks in tables])
    return raw,raw.max(axis=1,keepdims=True)-raw


def lp(matrix):
    m,n = matrix.shape
    result = linprog([0]*n+[1],A_ub=np.column_stack((matrix, -np.ones(m))),
        b_ub=np.zeros(m),A_eq=[[1]*n+[0]],b_eq=[1],bounds=[(0,None)]*n+[(None,None)],
        method="highs")
    assert result.success
    return result.fun


class Verify(unittest.TestCase):
    def test_01_example_and_limits(self):
        data = json.loads((HERE.parent/"example.json").read_bytes())
        a = compare(data)
        self.assertEqual(a["fixed"]["normalized_regret"],"1/7")
        self.assertEqual(a["normalized_regret_bounds"],["2/21","2/21"])
        self.assertEqual({tuple(t["selected"]): t["probability"] for t in a["lottery"]},
                         {(1,):"1/3",(2,):"2/3"})
        r = compare(data,max_rounds=1)
        lo,hi = map(F,r["normalized_regret_bounds"])
        self.assertTrue(lo<=F(2,21)<=hi and not r["optimal"])
        with self.assertRaises(ValueError):
            compare(data,max_rounds=0)
        for k in (0,1,3):
            with self.subTest(k=k):
                z = compare(dict(data,max_items=k,max_cost=k,compare_selection=[]))
                self.assertTrue(z["optimal"])

    def test_02_all_small(self):
        groups = tables = cases = all_comparisons = 0
        for n in range(1,6):
            cells = [(l,r) for l in range(n) for r in range(l,min(l+3,n))]
            grouped = defaultdict(list)
            for mass in range(1,4):
                for blocks in combinations_with_replacement(cells,mass):
                    key = tuple(tuple(sum(interval[j]==i for interval in blocks)
                                      for i in range(n)) for j in range(2))
                    grouped[key].append(blocks)
                    tables += 1
            for (s,e),laws in grouped.items():
                groups += 1
                law = Endpoints(s,e)
                for c,k,B in [([1]*n,1,1),([i%3 for i in range(n)],min(3,n),2)]:
                    choices = feasible(c,k,B)
                    raw,regret = brute_payoffs(laws,choices)
                    solution = solve_mixed(law,c,k,B)
                    self.assertTrue(solution.closed)
                    self.assertAlmostEqual(float(solution.upper),lp(regret),places=8)
                    self.assertLessEqual(solution.midpoint_regret,2*solution.upper)
                    self.assertLessEqual(solution.upper,int(regret.max(axis=0).min()))
                    # A single witness for each Y, simultaneously attaining all columns.
                    for j,y in enumerate(choices):
                        w = law.witness(y)
                        key = sorted((i-h,i) for i,h in zip(*np.nonzero(w)) for _ in range(w[i,h]))
                        i = laws.index(tuple(key))
                        np.testing.assert_array_equal(raw[i,j]-raw[i],(raw[:,[j]]-raw).max(axis=0))
                        all_comparisons += len(choices)
                    # Test the returned lottery directly against every compatible table.
                    self.assertEqual(solution.upper,max(sum(p*int(row[choices.index(tuple(x))])
                         for p,x in solution.selection) for row in regret))
                    cases += 1
        print("tables / groups / budgets / witness pairs",tables,groups,cases,all_comparisons)

    def test_03_ratio_and_no_gain(self):
        a = solve_mixed(Endpoints([1,1,1,0],[0,1,1,1]),[1]*4,1)
        self.assertEqual(a.upper,F(1,2))
        self.assertEqual(a.midpoint_regret,1)
        # Fixed option with a certain mass 3 and two competitors ranging from 0 to 4.
        law = Endpoints([3,4,4,4,0],[3,0,4,4,4])
        b = solve_mixed(law,[1]*5,1)
        self.assertEqual(b.upper,1)
        self.assertEqual(b.midpoint_regret,1)

    def test_04_arbitrary_integer_and_boundaries(self):
        rng = Random(20261216)
        for _ in range(170):
            n = rng.randint(3,10)
            w = np.zeros((n,3),dtype=np.int64)
            gaps = [rng.random()<.18 for i in range(n)]
            for j in range(n):
                for length in range(min(3,j+1)):
                    if not any(gaps[j-length:j]):
                        w[j,length] = rng.randrange(17)*(1 if rng.random()<.5 else 10**12)
            law = Endpoints.from_joint(w,gaps)
            c = [rng.randrange(5) for i in range(n)]
            k,B = rng.randrange(n+1),rng.randrange(10)
            _,cc,K,bb = validated(w,c,k,B)
            for d in [29,2**140+3]:
                u = [rng.randrange(int(v)*d+1) for v in law.delta]
                x,score = optimize(law,cc,K,bb,u,d)
                def value(m):
                    a = [0]+list(m)+[0]
                    return law.bounds(m)[0]*d+sum(u[i] for i in range(n) if a[i:i+3]==[0,1,0])
                self.assertEqual(value(x),score*d)
                self.assertEqual(max(map(value,feasible(c,k,B))),score*d)

    def test_05_signed_restricted_games(self):
        rng = Random(144)
        for _ in range(65):
            m,n = rng.randint(1,9),rng.randint(1,9)
            a = np.array([[rng.randint(-30,30) for j in range(n)] for i in range(m)])
            self.assertAlmostEqual(float(game(a)[2]),lp(a),places=8)

    def test_06_partial_round_certificates(self):
        rng = Random(88)
        for _ in range(70):
            w = np.zeros((8,3),dtype=np.int64)
            for i in range(1,8):
                w[i,1] = rng.randrange(5,20)
            law = Endpoints.from_joint(w)
            full = solve_mixed(law,[1]*8,2,max_rounds=None)
            for t in [1,2,3,4]:
                stop = solve_mixed(law,[1]*8,2,max_rounds=t)
                self.assertLessEqual(stop.lower,full.upper)
                self.assertGreaterEqual(stop.upper,full.upper)
                self.assertEqual(stop.closed,stop.lower==stop.upper)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    unittest.main(verbosity=2)
