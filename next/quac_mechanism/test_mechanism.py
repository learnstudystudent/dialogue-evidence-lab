"""Offline boundary tests and an independent full-dev lookup audit."""
import json
import unittest

from mechanism import (Anchor, HERE, Lookup, POS, exact_predictions, limited,
                       predict, source)
from audit import chunks


class Tests(unittest.TestCase):
    def test_overlapping_and_across_documents(self):
        idx = source.Index([("aaa shared", "A", "", []), ("end shared", "B", "", [])], False)
        lookup = Lookup(idx)
        self.assertEqual(lookup.find("aa").status, "multiple")
        self.assertEqual(lookup.find("shared").status, "multiple")
        self.assertEqual(lookup.find("sharedend").status, "unmatched")
        self.assertEqual(lookup.find("shared\0end").status, "unmatched")
        self.assertEqual(lookup.find("CANNOTANSWER").status, "unanswerable")
        self.assertEqual(lookup.find("end"), Anchor("unique", 1, 0, (1,)))

    def test_boundary_fallback_and_cost(self):
        text = " ".join(f"w{i}." for i in range(20))
        idx = source.Index([(text,"A","",[]), ("A short line.","B","",[])], False)
        lookup = Lookup(idx)
        anchor = lookup.find("w18. w19.")
        self.assertEqual(anchor.sentences, (18,19))
        out = exact_predictions(idx, anchor, (0,))
        self.assertEqual(out[0], (18,19))
        self.assertEqual(out[1], tuple(range(14,20)))
        self.assertEqual(out[4], (18,))
        self.assertEqual(out[5], tuple(range(10,20)))
        self.assertEqual(out[6], tuple(range(10,20)))
        short = exact_predictions(idx, lookup.find("short"), (0,))
        self.assertEqual(short[5], (20,))
        self.assertEqual(short[6], (20,))
        self.assertEqual(limited(idx, (20,0), 1), (0,))
        fallback = exact_predictions(idx, lookup.find("missing"), (0,))
        self.assertEqual(fallback, ((0,),)*7 + ((),)*3)

    def test_visible_history_only(self):
        class Guard(dict):
            def __getitem__(self, field):
                if field != "question":
                    raise AssertionError("Attempted to read unseen answer")
                return super().__getitem__(field)
        text = " ".join(f"word{i}." for i in range(25))
        idx = source.Index([(text,"A","",[])], False)
        qa = [{"question":"word6","orig_answer":{"text":"word14"}},
              Guard(question="word1")]
        prior, _, out, _ = next(predict(idx, Lookup(idx), source.visible_stream(qa)))
        self.assertEqual(prior.sentences, (14,))
        self.assertEqual(out[POS["front"]], tuple(range(14,24)))
        self.assertEqual(out[POS["N.raw"]], out[POS["Q.raw"]])
        self.assertEqual(out[POS["P.raw"]], out[POS["R.raw"]])

    def test_independent_unique_lookup_and_coverage(self):
        # Re-run by scanning each separate document. No calls to Lookup, Index or predict.
        data = source.load_data(offline=True)
        target = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        dialogs = [(p["context"].rstrip().removesuffix("CANNOTANSWER").rstrip(), p["qas"])
                   for a in data for p in a["paragraphs"]]
        docs = sorted({t for t,_ in dialogs})
        def resolve(raw):
            if raw == "CANNOTANSWER":
                return "unanswerable", None, None
            found = None
            for d,doc in enumerate(docs):
                offset = doc.find(raw)
                if offset < 0:
                    continue
                if found or doc.find(raw, offset+1) >= 0:
                    return "multiple", None, None
                found = ("unique", d, offset)
            return found or ("unmatched", None, None)
        matches = {q["orig_answer"]["text"]: resolve(q["orig_answer"]["text"])
                   for _,qas in dialogs for q in qas[:-1]}
        for name, protect in (("punctuation",False), ("protected",True)):
            spans = [list(chunks(doc, protect)) for doc in docs]
            stats = {k:0 for k in ("unanswerable","unique","multiple","unmatched")}
            counts = {k:0 for k in ("front","balanced","back","front_shift","balanced_shift")}
            for text, qas in dialogs:
                for prev, cur in zip(qas, qas[1:]):
                    refs = [a for a in cur["answers"] if a["text"] != "CANNOTANSWER"]
                    if not refs:
                        continue
                    raw = prev["orig_answer"]["text"]
                    status, d, k = matches[raw]
                    stats[status] += 1
                    if status != "unique":
                        continue
                    self.assertEqual(text, docs[d])
                    self.assertEqual(k, prev["orig_answer"]["answer_start"])
                    k += len(raw)-len(raw.lstrip())
                    i = next(j for j,(lo,hi) in enumerate(spans[d]) if lo <= k < hi)
                    for variant, left in zip(counts,(0,4,9,0,4),strict=True):
                        first = i-left
                        if variant.endswith("shift"):
                            first = max(0,min(first,len(spans[d])-10))
                        lo = spans[d][max(0,first)][0]
                        hi = spans[d][min(first+9,len(spans[d])-1)][1]
                        counts[variant] += any(
                            lo <= a["answer_start"]+len(a["text"])-len(a["text"].lstrip())
                            and hi >= a["answer_start"]+len(a["text"].rstrip()) for a in refs)
            for k,v in stats.items():
                self.assertEqual(target[name]["selection"][k], v)
            for k,v in counts.items():
                self.assertEqual(target[name]["subsets"]["unique"]["metrics"][k]["complete"], v)


if __name__ == "__main__":
    unittest.main()
