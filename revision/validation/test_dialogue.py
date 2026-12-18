import unittest
from dialogue import Session, clock, parse_setup


class DialogueTests(unittest.TestCase):
    def test_fixed_vs_relative(self):
        for initial, expected in [("提醒固定在14:00", "提醒 14:00"),
                                  ("提醒始终比会议早60分钟", "提醒 16:00")]:
            for compact in (True, False):
                a = Session.start("会议定在15:00，"+initial, ["提醒"], compact=compact)
                self.assertEqual(a.describe(), "提醒 14:00")
                self.assertEqual(a.revise("会议改到17:00").describe(), expected)
                self.assertEqual(a.describe(), "提醒 14:00")

    def test_same_values_same_single_edits_different_second_answers(self):
        start1 = "会议定在15:00，预备会始终比会议早30分钟，提醒始终比预备会早30分钟"
        start2 = "预备会定在14:30，会议始终比预备会晚30分钟，提醒始终比会议早60分钟"
        a, b = [Session.start(x, ["提醒"]) for x in (start1, start2)]
        self.assertEqual(parse_setup(start1)[0], parse_setup(start2)[0])
        e1, e2 = "会议改到17:00", "预备会保持在14:30"
        for e in [e1, e2]:
            self.assertEqual(a.revise(e).describe(), b.revise(e).describe())
        self.assertEqual(a.revise(e1).revise(e2).describe(), "提醒 14:00")
        self.assertEqual(b.revise(e1).revise(e2).describe(), "提醒 16:00")
        for x in [start1, start2]:
            d = Session.start(x, ["提醒"], compact=True)
            c = d.revise(e1 + "，" + e2)
            self.assertEqual(c.outcomes(), ({}, (({"提醒": 840}, {"提醒": 960}),)))
            self.assertEqual(c.revise("提醒改到14:00").describe(), "提醒 14:00")

    def test_persistent_pin_and_replacement(self):
        s = Session.start("提醒始终比会议早60分钟，会议定在15:00", ["提醒"])
        s = s.revise("提醒保持在14:00")
        self.assertEqual(s.revise("会议改到17:00").describe(), "提醒 14:00")
        self.assertEqual(s.revise("提醒改到13:20").describe(), "提醒 13:20")

    def test_malformed_and_unsupported(self):
        for text in ["会议取消", "会议定在25:00", "提醒始终比会议早60分钟",
                     "会议定在9:00，会议定在10:00", "会议始终比提醒早60分钟，提醒始终比会议早60分钟"]:
            with self.assertRaises(ValueError):
                parse_setup(text)
        s = Session.start("会议定在15:00", ["会议"])
        for text in ["会议改到15:00，会议改到15:30", "会议取消", "如果会议改到12:00", "提醒改到15:00"]:
            with self.assertRaises(ValueError):
                s.revise(text)

    def test_cross_day(self):
        self.assertEqual(clock(1441), "+1天 00:01")
        d = Session.start("会议定在0:15，提醒始终比会议早30分钟", ["提醒"])
        self.assertEqual(d.describe(), "提醒 -1天 23:45")
