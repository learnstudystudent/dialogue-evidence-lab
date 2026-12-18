"""Offline invariants. No download and no raw data required."""
import unittest

from coqa import (Lookup, POS, anchor_window, base, cost, judge, normalize,
                  predict, rationale, single_variants, visible)


class CoqaChecks(unittest.TestCase):
    def test_normalization(self):
        self.assertEqual(normalize(" A  RED fox. "), "red fox")
        self.assertEqual(normalize("The"), "the")
        self.assertEqual(normalize("UNKNOWN!"), "unknown")

    def test_offset_and_disagreement(self):
        text = "First item. Another item."
        idx = base.Index([(text,"","",[])],False)
        ref = {"turn_id":3,"span_start":0,"span_end":11,"span_text":"First item.","input_text":"The item"}
        self.assertEqual(judge(idx,text,3,ref,[ref]*3), ({0},"strict"))
        duplicates = dict(ref,span_text="item",span_start=6,span_end=10)
        self.assertEqual(judge(idx,text,3,duplicates,[duplicates]*3)[1],"ambiguous_rationale")
        self.assertEqual(rationale(idx,text,dict(ref,span_end=10))[1],"span_text_mismatch")
        self.assertEqual(judge(idx,text,3,ref,[ref]*2)[1],"missing_additional")
        self.assertEqual(judge(idx,text,3,ref,[ref,ref,dict(ref,input_text="Unknown")])[1],
                         "additional_unknown_or_empty")
        alternate = dict(ref,span_text="Another item.",span_start=12,span_end=25)
        self.assertEqual(judge(idx,text,3,ref,[ref,ref,alternate])[1],"rationale_groups_disagree")
        self.assertEqual(judge(idx,text,3,ref,[ref,ref,dict(ref,input_text="other")])[1],
                         "natural_answers_disagree")

    def test_no_rationale_access(self):
        class NaturalOnly(dict):
            def __getitem__(self, field):
                if field != "input_text":
                    raise AssertionError("A hidden annotation was read by the ranker")
                return super().__getitem__(field)
        class ReadingForbidden(dict):
            def __getitem__(self, field):
                raise AssertionError("The current answer was accessed before prediction")
        story = " ".join(f"word{i}." for i in range(25))
        idx = base.Index([(story,"","",[])],False)
        dialog = {"questions":[NaturalOnly(input_text="word4"),NaturalOnly(input_text="word9")],
                  "answers":[NaturalOnly(input_text="word22"),ReadingForbidden()]}
        out,zero,status,_ = next(predict(idx,Lookup(idx),visible(dialog)))
        self.assertEqual(status,"unique")
        self.assertEqual(out[POS["E10"]],(22,23,24))
        self.assertEqual(out[POS["R10"]],(22,23,24))
        self.assertNotIn(22,out[POS["Q.raw"]])
        self.assertIn(22,out[POS["B.raw"]])
        self.assertEqual(zero,[0,0,0,0])

    def test_ties_and_fallback(self):
        story = " ".join(f"term{i}." for i in range(25))
        idx = base.Index([(story,"","",[])],False)
        stream = [("term1",None),("term2","unknown")]
        out,zero,status,short = next(predict(idx,Lookup(idx),stream))
        self.assertTrue(short)
        self.assertEqual(status,"unanswerable")
        self.assertEqual(zero[-1],1)
        self.assertEqual(out[POS["E10"]],out[POS["B.F"]])
        self.assertEqual(out[POS["Epm_no_fallback"]],())
        self.assertEqual(out[POS["R10"]],tuple(range(10)))

    def test_short_document_and_budgets(self):
        long = " ".join(f"z{i}." for i in range(25))
        idx = base.Index([("a b c. d.","","",[]),(long,"","",[])],False)
        self.assertEqual(anchor_window(idx,1,0,True),(0,1))
        self.assertEqual(anchor_window(idx,1,0,False),(1,))
        self.assertEqual(anchor_window(idx,2,4,False),tuple(range(2,8)))
        self.assertEqual(anchor_window(idx,2,4,True),tuple(range(2,12)))
        for anchor in range(idx.n):
            out = single_variants(idx,anchor,3)
            self.assertTrue(all(cost(idx,seq)<=3 for seq in out[-4:]))
            self.assertTrue(set(out[4]) <= set(out[0]))
            self.assertTrue(set(out[5]) <= set(out[2]))

    def test_rationale_crosses_sentences(self):
        story = "One clause. Next clause. End."
        idx = base.Index([(story,"","",[])],False)
        ref = {"span_text":"clause. Next","span_start":4,"span_end":16}
        self.assertEqual(rationale(idx,story,ref),({0,1},"ok"))
        self.assertEqual(rationale(idx,story,dict(ref,span_start=-1))[1],"offset_invalid")


if __name__ == "__main__":
    unittest.main()
