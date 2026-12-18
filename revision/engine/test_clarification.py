"""Regression cases for joint answers after crossing the single-edit budget."""

from itertools import product
import unittest

from engine import Plan, clarify, compile_plan


class ClarificationTests(unittest.TestCase):
    def setUp(self):
        self.values = {"a": 60, "b": 80, "x": 90, "y": 95, "z": 5, "u": 7}
        p = compile_plan(self.values, {"a": "b", "x": "a", "y": "a"},
                         ["x", "y", "z"], 1)
        self.plan = Plan.from_json(p.to_json())

    def test_shared_shift_exactly_two_joint_outcomes(self):
        c = clarify(self.plan, {"a": 61, "b": 70, "u": 60})
        self.assertEqual(c.certain, {"z": 5})
        self.assertEqual(c.count, 2)
        q, = c.questions
        self.assertEqual(q.targets, ("x", "y"))
        self.assertEqual(q.deltas, (-10, 1))
        self.assertEqual(q.options, ({"x": 80, "y": 85}, {"x": 91, "y": 96}))
        self.assertIn("x=80", q.prompt)
        self.assertEqual(c.resolve([-10]), {"x": 80, "y": 85, "z": 5})
        self.assertEqual(c.resolve([1]), {"x": 91, "y": 96, "z": 5})
        c.certain.clear()
        q.options[0].clear()
        self.assertEqual(c.resolve([-10]), {"x": 80, "y": 85, "z": 5})
        self.assertEqual(self.plan.k, 1)
        with self.assertRaises(ValueError):
            self.plan.apply({"a": 61, "b": 70})

    def test_zero_delta_can_be_a_real_choice(self):
        c = clarify(self.plan, {"a": 60, "b": 70, "x": 90})
        q, = c.questions
        self.assertEqual(q.targets, ("y",))
        self.assertEqual(q.deltas, (-10, 0))
        self.assertEqual(c.resolve([0]), {"x": 90, "y": 95, "z": 5})
        self.assertEqual(c.resolve([-10]), {"x": 90, "y": 85, "z": 5})

    def test_fully_shielded_and_equal_shifts_never_ask(self):
        shielded = clarify(self.plan, {"a": 61, "b": 70, "x": 90, "y": 99})
        same = clarify(self.plan, {"a": 65, "b": 85})
        for c in (shielded, same):
            self.assertEqual(c.questions, ())
            self.assertEqual(c.count, 1)
        self.assertEqual(shielded.resolve(), {"x": 90, "y": 99, "z": 5})
        self.assertEqual(same.resolve(), {"x": 95, "y": 100, "z": 5})

    def test_explicit_target_at_block_end_wins_for_descendants(self):
        p = compile_plan({"a": 0, "b": 1, "x": 2, "y": 3},
                         {"y": "x", "x": "a", "a": "b"}, ["x", "y"], 1)
        c = clarify(p, {"a": 100, "b": 200, "x": 2})
        self.assertEqual(c.count, 1)
        self.assertEqual(c.resolve(), {"x": 2, "y": 3})
        q, = clarify(p, {"a": 100, "b": 200}).questions
        self.assertEqual(q.targets, ("x", "y"))

    def test_nested_blocks_independent_even_with_identical_choices(self):
        # a,b lie above x and y. c,d lead only to y. x's outcome must
        # remain independent of y despite the two identical shift menus.
        p = compile_plan(dict.fromkeys("abcdxy", 0),
                         {"a": "b", "x": "a", "c": "a", "d": "c", "y": "d"},
                         ["x", "y"], 1)
        c = clarify(p, {"a": 1, "b": 2, "c": 1, "d": 2})
        self.assertEqual([q.targets for q in c.questions], [("x",), ("y",)])
        self.assertEqual(c.count, 4)
        for x, y in product((1, 2), repeat=2):
            self.assertEqual(c.resolve([x, y]), {"x": x, "y": y})

    def test_single_edit_consistency_and_empty_output(self):
        for changes in [{}, *({x: 100} for x in self.values)]:
            self.assertEqual(clarify(self.plan, changes).resolve(), self.plan.apply(changes))
        empty = clarify(compile_plan(self.values, {}, [], 1), self.values)
        self.assertEqual(empty.resolve(), {})
        self.assertEqual(empty.count, 1)

    def test_reject_invalid_edits_and_selections(self):
        for updates in ({"u": True}, {"no": 1}, {2: 2}, [], {"x": 5.0}):
            with self.subTest(updates=updates), self.assertRaises(ValueError):
                clarify(self.plan, updates)
        for p in (compile_plan({}, {}, [], 2), None):
            with self.assertRaises(ValueError):
                clarify(p, {})
        c = clarify(self.plan, {"a": 61, "b": 70})
        for choice in ([], [1, 1], [True], [0], [1.0], "1", {1}, {1: -10}, None):
            with self.subTest(choice=choice), self.assertRaises(ValueError):
                c.resolve(choice)

    def test_exponential_count_is_not_expanded(self):
        values, parents, targets, updates = {}, {}, [], {}
        for i in range(128):
            a, b, t = f"a{i}", f"b{i}", f"t{i}"
            values.update({a: 0, b: 0, t: 0})
            parents.update({t: b, b: a})
            targets.append(t)
            updates.update({a: 1, b: -1})
        c = clarify(compile_plan(values, parents, targets, 1), updates)
        self.assertEqual(c.count, 2**128)
        self.assertEqual(len(c.questions), 128)
        self.assertEqual(c.resolve([1] * 128), dict.fromkeys(targets, 1))


if __name__ == "__main__":
    unittest.main()
