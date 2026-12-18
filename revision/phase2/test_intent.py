import unittest
from engine.linear import compile_linear
from engine.intent import propose, interpret


class ProposalTests(unittest.TestCase):
    def setUp(self):
        self.s=compile_linear({"原料":30,"工时":15,"费用":45},
                              {"费用":{"原料":1,"工时":1}},["费用"],2).state()

    def test_stop(self):
        for raw in ["[]",'{"原料":false}','{"原料":10,"原料":10}','{"作废":0}',
                    '{"工时":3,"费用":45,"原料":1}',"请修改",None]:
            d=propose(self.s,raw)
            self.assertEqual(d.status,"invalid")
            self.assertIsNone(d.after)
            self.assertEqual(self.s.read()["费用"],45)

    def test_preview(self):
        cmd=interpret(self.s,"原料改为50。",lambda context:'{"原料":50}')
        self.assertEqual(cmd.status,"preview")
        self.assertEqual(cmd.changes(),{"费用":(45,65)})
        self.assertEqual(self.s.read()["费用"],45)
        restore=propose(cmd.after,"{}",release=["原料"])
        self.assertEqual(restore.after.read()["费用"],45)
        same=propose(self.s,'{"原料":50,"费用":45}')
        self.assertFalse(same.changes())
        self.assertIn(("费用",45),same.after.pins)

    def test_refuse_ambiguous(self):
        for raw in ["?","{}"]:
            d=propose(self.s,raw)
            self.assertEqual(d.status,"clarify")
            self.assertIsNone(d.after)
