"""Run from the project root with python -B -m unittest engine.test_plan."""

import json
import unittest
from dataclasses import FrozenInstanceError
from itertools import combinations, product

from engine import Plan, compile_plan


class PlanTests(unittest.TestCase):
    def test_identical_values_different_intents(self):
        values = {"开会": 900, "提醒": 840}
        fixed = compile_plan(values, {}, ["提醒"], 1)
        relative = compile_plan(values, {"提醒": "开会"}, ["提醒"], 1)
        self.assertEqual(relative.apply({}), fixed.apply({}))
        self.assertEqual(relative.apply({"开会": 1020}), {"提醒": 960})
        self.assertEqual(fixed.apply({"开会": 1020}), {"提醒": 840})
        self.assertEqual(relative.apply({"提醒": 800}), {"提醒": 800})
        self.assertEqual(relative.apply({}), {"提醒": 840})

    def test_order_matters_exactly_when_anchors_can_compete(self):
        values = {"a": 0, "b": 10, "t": 20}
        ab = {"t": "b", "b": "a"}
        ba = {"t": "a", "a": "b"}
        one = compile_plan(values, ab, ["t"], 1)
        other = compile_plan(values, ba, ["t"], 1)
        self.assertEqual(one, other)
        self.assertEqual(one.to_json(), other.to_json())
        self.assertEqual(one.signature(), (("t", ("a", "b", "t")),))
        p, q = (compile_plan(values, forest, ["t"], 2) for forest in [ab, ba])
        self.assertNotEqual(p, q)
        self.assertEqual(p.signature(), (("t", ("t", "b", "a")),))
        edit = {"a": 100, "b": 10}
        self.assertEqual(p.apply(edit), {"t": 20})
        self.assertEqual(q.apply(edit), {"t": 120})
        self.assertEqual(q.apply(dict(reversed(edit.items()))), q.apply(edit))

    def test_equal_assignment_shields_an_entire_subtree(self):
        p = compile_plan(
            {"r": -5, "x": 4, "a": 9, "b": 11, "c": 0},
            {"x": "r", "a": "x", "b": "x", "c": "r"},
            ["a", "b", "c", "r"], 3,
        )
        self.assertEqual(p.apply({"r": 5, "x": 4, "b": 2}),
                         {"r": 5, "a": 9, "b": 2, "c": 10})

    def test_irrelevant_changes_do_not_leak(self):
        values = {"x": 100, "y": 50, "z": 1}
        p = compile_plan(values, {"x": "y", "z": "y"}, ["x"], 2)
        q = compile_plan({**values, "z": 42}, {"x": "y"}, ["x"], 2)
        self.assertEqual(p, q)
        self.assertEqual(p.apply({"z": 99, "y": 51}), {"x": 101})
        self.assertIsNone(json.loads(p.to_json())["values"]["z"])
        self.assertEqual(Plan.from_json(p.to_json()), p)

    def test_immutable_and_canonical(self):
        values = {"r": 10, "a": 2, "b": 3}
        parents = {"b": "r", "a": "r"}
        targets = ["b", "a"]
        p = compile_plan(values, parents, targets, 2)
        q = compile_plan(dict(reversed(values.items())), {"a": "r", "b": "r", "r": None},
                         reversed(targets), 2)
        values.clear()
        parents.clear()
        targets.clear()
        self.assertEqual(p.targets, ("a", "b"))
        self.assertEqual(p.apply({"r": 9}), {"a": 1, "b": 2})
        self.assertEqual(p.to_json(), q.to_json())
        self.assertEqual(hash(p), hash(q))
        with self.assertRaises(FrozenInstanceError):
            p.k = 3

    def test_empty_and_oversized_budget(self):
        for fields in [{}, {"a": 7}]:
            p = compile_plan(fields, {}, [], 100)
            self.assertEqual(p.apply(fields), {})
            self.assertEqual(p.signature(), ())
            self.assertEqual(Plan.from_json(p.to_json()), p)

    def test_validate_even_unobserved_components(self):
        for forest in [{"a": "a"}, {"a": "b", "b": "a"}, {"b": "absent"},
                       {"absent": None}, {"t": False}, {"a": ["b"]}, []]:
            with self.subTest(forest=forest), self.assertRaises(ValueError):
                compile_plan({"a": 1, "b": 2, "t": 3}, forest, ["t"], 1)

    def test_type_and_budget_errors(self):
        for fields in [{1: 1}, {"": 1}, {"a": True}, {"a": 1.2}, []]:
            with self.subTest(fields=fields), self.assertRaises(ValueError):
                compile_plan(fields, {}, [], 1)
        for targets in ["a", ["z"], ["a", "a"], None, [1]]:
            with self.subTest(targets=targets), self.assertRaises(ValueError):
                compile_plan({"a": 1}, {}, targets, 1)
        for k in [0, -1, 1.0, True, None]:
            with self.subTest(k=k), self.assertRaises(ValueError):
                compile_plan({"a": 1}, {}, [], k)
        p = compile_plan({"a": 1, "b": 2}, {}, ["a"], 1)
        for updates in [{"a": 1, "b": 2}, {"c": 1}, {"a": True}, {"b": None}, []]:
            with self.subTest(updates=updates), self.assertRaises(ValueError):
                p.apply(updates)

    def test_reject_inconsistent_snapshots(self):
        p = compile_plan({"x": 7, "r": 0}, {"x": "r"}, ["x"], 1)
        raw = json.loads(p.to_json())
        for patch in [{"version": True}, {"extra": 1}, {"parents": {"r": "x", "x": "r"}},
                      {"k": 0}, {"targets": []}, {"values": {"x": None, "r": 0}}]:
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                Plan.from_json(json.dumps({**raw, **patch}))
        with self.assertRaises(ValueError):
            Plan.from_json('{"version":1,' + p.to_json()[1:])

    def test_long_chain_is_iterative(self):
        values = {str(i): i for i in range(3000)}
        forest = {str(i): str(i - 1) for i in range(1, 3000)}
        for k in (1, 2):
            p = compile_plan(values, forest, ["2999"], k)
            self.assertEqual(p.apply({"0": 1}), {"2999": 3000})
            self.assertEqual(Plan.from_json(p.to_json()), p)

    def test_all_four_node_forests_canonical_and_lossless(self):
        # Source-path oracle independent of trimming, blocks and the runtime.
        names = tuple("abcd")
        values = dict(zip(names, [1, 2, 3, 4]))
        equivalent = {}
        count = 0
        for links in product((None, *names), repeat=4):
            parents = dict(zip(names, links))
            paths = {}
            for target in names:
                path = []
                x = target
                while x is not None and x not in path:
                    path.append(x)
                    x = parents[x]
                if x is not None:
                    break
                paths[target] = tuple(path)
            if len(paths) < 4:
                continue
            count += 1
            for size in range(5):
                for targets in combinations(names, size):
                    for k in (1, 2):
                        signature = tuple((t, tuple(sorted(paths[t])) if k == 1 else paths[t])
                                          for t in targets)
                        plan = compile_plan(values, parents, targets, k)
                        self.assertEqual(plan.signature(), signature)
                        text = plan.to_json()
                        self.assertEqual(equivalent.setdefault((k, signature), text), text)
                        self.assertEqual(Plan.from_json(text), plan)
        self.assertEqual(count, 125)


if __name__ == "__main__":
    unittest.main()
