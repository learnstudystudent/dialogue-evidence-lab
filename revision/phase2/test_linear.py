import unittest
import json
from fractions import Fraction as Q
from engine.linear import LinearPlan, compile_linear, conditional_response


class ExactTests(unittest.TestCase):
    def test_three_way(self):
        a = dict(b=dict(a=1), c=dict(a=-1,b=1), d=dict(a=1,b=-1,c=1))
        b = dict(c=dict(b=1), d=dict(b=-1,c=1))
        def models(k):
            return [compile_linear(dict.fromkeys("abcd", 0), p, ["d"], k) for p in (a,b)]
        for k in [1,2]:
            p,q = models(k)
            self.assertEqual(p.to_json(), q.to_json())
            with self.assertRaises(ValueError):
                p.apply(dict(a=1,b=0,c=0))
        self.assertEqual([m.apply(dict(a=1,b=0,c=0))["d"] for m in models(3)], [1,0])

    def test_multiple_parents_and_release(self):
        p = compile_linear(dict(a=1,b=2,c=5,d=0),
              dict(c=dict(a=Q(1,3),b=-1),d=dict(c=3,a=1)), ["c","d"], 4)
        state = LinearPlan.from_json(p.to_json()).state()
        moved = state.revise(dict(a=2,b=4))
        self.assertEqual(moved.read(), dict(c=Q(10,3),d=-4))
        freeze = moved.revise(dict(c=5))
        self.assertEqual(freeze.read(), dict(c=5,d=1))
        self.assertEqual(freeze.revise({}, release=["c"]).read(), moved.read())
        self.assertEqual(freeze.revise(dict(a=4)).read(), dict(c=5,d=3))
        self.assertEqual(state.read(), dict(c=5,d=0))
        with self.assertRaises(ValueError):
            moved.revise(dict(b=4),release=["b"])
        with self.assertRaises(ValueError):
            moved.revise({},release=["d"])

    def test_inputs(self):
        base = dict(a=0,b=1)
        for bad in (dict(c={}), dict(a=dict(x=1)), dict(a=dict(a=1)),
                    dict(a=dict(b=1), b=dict(a=1)), dict(a=dict(b=1.2))):
            with self.assertRaises(ValueError):
                compile_linear(base,bad,["b"],1)
        p = compile_linear(base,dict(b=dict(a=-2)),["b"],1)
        for edits in [dict(a=True),dict(m=0),dict(a=1,b=1),dict(b=None)]:
            with self.assertRaises(ValueError):
                p.apply(edits)
        raw = p.to_json()
        for s in [raw.replace('"v":1', '"v":1,"v":1'), raw.replace('"-2"', '"5/0"'),
                  raw.replace('"k":1', '"k":true'),json.dumps(dict(columns={}))]:
            with self.assertRaises(ValueError):
                LinearPlan.from_json(s)

    def test_predict_bridge(self):
        self.assertEqual(conditional_response(2,6,7,"D"),11)
        self.assertEqual(conditional_response(2,6,7,"F"),6)
        self.assertEqual(conditional_response(2,6,7,"?"),"?")
        self.assertEqual(conditional_response(2,6,2,"?"),6)
        with self.assertRaises(ValueError):
            conditional_response(1,2,3,"bad")
