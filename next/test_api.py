"""Check the public one-based JSON interface independently of hidden model arrays."""
import json
import unittest
from select_evidence import ROOT, recommend


class Api(unittest.TestCase):
    def setUp(self):
        self.d = json.loads((ROOT/'example.json').read_bytes())

    def check_witness(self,r):
        case = r["worst_case"]
        a,b = [0]*len(r["fitted_start"]),[0]*len(r["fitted_end"])
        money = dict(selected=0,rival=0)
        for entry in case["compatible_intervals"]:
            i,j,m = (entry[k] for k in ("first","last","mass"))
            self.assertTrue(1<=i<=j<=len(a) and j-i<3 and m>0)
            a[i-1]+=m
            b[j-1]+=m
            for key,x in [("selected",r["selected"]),("rival",case["rival"])]:
                if set(range(i,j+1)) <= set(x):
                    money[key]+=m
        self.assertEqual((a,b),(r["fitted_start"],r["fitted_end"]))
        self.assertEqual(r["worst_regret"],money["rival"]-money["selected"])
        self.assertEqual(case["selected_score"],money["selected"])
        self.assertEqual(case["rival_score"],money["rival"])
        self.assertEqual(json.loads(json.dumps(r)),r)

    def test_example(self):
        r = recommend(self.d)
        self.check_witness(r)
        self.assertTrue(r["minimax_proved"])
        self.assertEqual((r["selected"],r["maximin_selection"]),([2],[1]))
        self.assertEqual(r["minimax_range"],[1,1])
        self.assertEqual(r["comparison"]["selected_minus_other"],[-1,2])
        self.assertEqual(r["comparison"]["other_worst_regret"],2)

    def test_truncated(self):
        d = dict(start_mass=[4,4,4,0],end_mass=[0,4,4,4],costs=[1]*4,max_items=1,max_cost=1)
        a,b = recommend(d,max_nodes=1),recommend(d)
        self.check_witness(a)
        self.check_witness(b)
        self.assertFalse(a["minimax_proved"])
        self.assertEqual(a["minimax_range"],[2,4])
        self.assertEqual(b["minimax_range"],[4,4])
        self.assertTrue(b["minimax_proved"])

    def test_repair_and_boundaries(self):
        d = dict(self.d,break_after=[1])
        with self.assertRaises(ValueError):
            recommend(d)
        r = recommend(d,repair=True)
        self.check_witness(r)
        self.assertAlmostEqual(r["fraction_retained"],4/7)
        self.assertTrue(all(t["first"]>1 or t["last"]==1 for t in r["worst_case"]["compatible_intervals"]))
        u = dict(self.d,start_mass=[0,0,1],end_mass=[1,0,0])
        with self.assertRaises(ValueError):
            recommend(u,repair=True)

    def test_invalid(self):
        for args in [dict(break_after=[0]),dict(unknown=[]),dict(compare_selection=[2,2]),
                     dict(start_mass=[True,2,1]),dict(max_items=True),dict(costs=[1,-1,2]),
                     dict(max_cost=1.5),dict(compare_selection=[1,2]),dict(end_mass=[2,2]),
                     dict(break_after=[4]),dict(start_mass=[0]*3,end_mass=[0]*3)]:
            with self.subTest(args=args),self.assertRaises((TypeError,ValueError)):
                recommend(dict(self.d,**args))
        with self.assertRaises(ValueError):
            recommend(self.d,max_nodes=0)

    def test_zero(self):
        for k in [0,1,2,3,50]:
            r = recommend(dict(self.d,max_items=k,max_cost=0,costs=[0,5,0],compare_selection=[]))
            self.check_witness(r)
            self.assertTrue(len(r["selected"])<=k)
            self.assertEqual(r["cost"],0)
            self.assertNotIn(2,r["selected"])


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    unittest.main(verbosity=2)
