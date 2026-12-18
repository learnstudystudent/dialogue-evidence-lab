"""Run with python -B -m unittest theory.test_wire"""

import unittest

from engine import compile_plan
from .codec import unrank_state
from .counts import count_states, min_bits
from .wire import pack, unpack


class WireTests(unittest.TestCase):
    def test_all_small_indices(self):
        for n in range(5):
            values = {str(i): -15 * i for i in range(n)}
            for t in range(n + 1):
                targets = list(values)[:t]
                for k in (1, 2, 4):
                    size = (min_bits(n, t, k) + 7) // 8
                    for i in range(count_states(n, t, k)):
                        payload = i.to_bytes(size, "big")
                        plan = unpack(payload, values, reversed(targets), k)
                        self.assertEqual(plan.signature(), unrank_state(values, targets, k, i))
                        self.assertEqual(pack(plan, values), payload)

    def test_executable(self):
        values = {"甲": 20, "乙": 22, "丙": 24, "丁": 30, "戊": -2, "己": 1}
        parents = {"甲": "乙", "乙": "丙", "丁": "丙", "丙": "戊"}
        targets = ("甲", "丁")
        for k in (1, 2, 3):
            plan = compile_plan(values, parents, targets, k)
            digest = pack(plan, values)
            self.assertEqual(len(digest), 2)
            clone = unpack(digest, values, reversed(targets), k)
            self.assertEqual(plan.to_json(), clone.to_json())
            for edit in ({}, {"己": 3}, {"戊": 8}, {"戊": 8, "丙": 24},
                         {"戊": 8, "丙": 11, "乙": 21}):
                if len(edit) <= k:
                    self.assertEqual(clone.apply(edit), plan.apply(edit))

    def test_invalid(self):
        values = {"a": 1, "b": 2, "c": 3}
        # Exactly five classes, so 05 is out of range even with zero padding.
        for bad in (b"", b"\x00\x00", b"\x05", b"\x80", b"\xff", bytearray([1]), None):
            with self.assertRaises(ValueError):
                unpack(bad, values, ["a"], 2)
        for targets, k in ((["a", "a"], 1), (["a"], 0), (["a"], True), (["x"], 1)):
            with self.assertRaises(ValueError):
                unpack(b"\x00", values, targets, k)
        plan = compile_plan(values, {"a": "b"}, ["a"], 1)
        for wrong in ({"a": 1, "b": 2}, dict(values, b=9), dict(values, c=False)):
            with self.assertRaises(ValueError):
                pack(plan, wrong)
