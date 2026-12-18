"""Offline checks without external modules, data, or network."""
from hashlib import sha256
import json
from pathlib import Path
import runpy
import unittest

BASE = Path(__file__).resolve().parent
repair = runpy.run_path(str(BASE.parent/"passage/preserve.py"))["repair"]
require = runpy.run_path(str(BASE/"lock.py"))["require"]


class Confirmation(unittest.TestCase):
    def test_chain(self):
        lock = require()
        self.assertEqual(lock,"7240c2628ea75b0d39a441aa06a1313cf61de3d9e18cababb6728a10dc577628")
        raw = (BASE/"results.json").read_bytes().replace(b"\r\n",b"\n")
        result = json.loads(raw)
        cert = json.loads((BASE/"audit.json").read_bytes())
        self.assertEqual(result["lock_sha256"],lock)
        self.assertEqual(sha256(raw).hexdigest(),cert["sha256"])
        self.assertEqual(cert["sha256"],"a4980c70b9fcad57a3912e09dded567e60528862877b107ca9044cf970bf6a48")
        self.assertTrue(cert["independently_checked"])
        self.assertEqual(cert["trace_sha256"],result["prediction_sha256"])
        self.assertEqual(cert["all_predictions"],result["prelabel_predictions"])
        self.assertEqual(cert["catalog_sentences"],result["catalog_sentences"])
        r = result["results"]
        self.assertEqual(cert["selections"],len(r["methods"])*result["prelabel_predictions"])
        self.assertEqual(cert["paired_comparisons"],len(r["comparisons"]))
        self.assertEqual(cert["complete_coverage_turns"],r["n"])
        self.assertEqual(sum(r["alternatives"].values()),r["n"])
        for label,c in r["comparisons"].items():
            a,b = label.split(" minus ")
            self.assertEqual(r["methods"][a]["hits"]-r["methods"][b]["hits"],c["net"])
            self.assertEqual(c["win"]-c["loss"],c["net"])
            self.assertEqual(round(100*c["net"]/r["n"],6),c["pp"])
        main = r["comparisons"]["keep.strict minus F"]
        self.assertEqual(main["loss"],0)
        self.assertGreater(main["ci_dialog"][0],0)
        m = r["methods"]["keep.strict"]
        self.assertEqual(m["loses_protected_paragraphs"],0)
        for k in ("words","sentences"):
            self.assertLessEqual(m[k],r["methods"]["F"][k])

    def test_strict(self):
        a = dict(id="A", words=[1], candidate=[1], selected=[1], score=1)
        b = dict(id="B", words=[2,1,1], candidate=[1], selected=[1], score=100)
        c = dict(id="C", words=[2], candidate=[1], selected=[], score=10)
        d = dict(id="D", words=[3], candidate=[1], selected=[], score=20)
        r = repair(dict(paragraphs=[a,b,c,d]))
        self.assertEqual(r["protected"],["A"])
        self.assertEqual(r["chosen"],["A","C"])
        self.assertEqual(r["selected_words"],r["previous_words"])
        self.assertEqual(r["selected_sentences"],r["previous_sentences"])
        self.assertEqual(r["added_outside_candidates"],0)
        self.assertEqual(repair(dict(paragraphs=[b]))["chosen"],[])


if __name__=="__main__":
    unittest.main()
