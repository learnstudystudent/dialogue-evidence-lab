"""Offline arithmetic and integrity checks, requiring only Python's standard library."""
import json
from pathlib import Path
import runpy
import unittest

HERE = Path(__file__).resolve().parent
seal = runpy.run_path(str(HERE/"seal.py"))


def load(name):
    return json.loads((HERE/name).read_bytes())


class Rolling(unittest.TestCase):
    def test_chain(self):
        report,audit = load("results.json"),load("audit.json")
        self.assertEqual(report["seal"],seal["require"]())
        self.assertEqual(report["seal"],"626f2f321b0d3d89128470c6020edac176f897d56e56897d49ff46ebbc86bd13")
        self.assertEqual(audit["results_sha256"],seal["digest"](HERE/"results.json"))
        self.assertEqual(audit["results_sha256"],"376f1a17da8c024ff1dc73987b9f4adff0bb42a2ed76ee0024137fb32e495d9a")
        self.assertEqual(audit["prediction_sha256"],report["prediction_sha256"])
        self.assertEqual(audit["method_selections"],13*report["before_scoring"])
        self.assertEqual(sum(v["queries"] for v in report["libraries"].values()),report["upstream_queries"])
        s = report["summary"]
        self.assertEqual(load("../confirm/results.json")["results"],s["configurations"]["fixed"])
        self.assertEqual(sum(s["first_available"].values()),1168)
        self.assertEqual(sum(s["original_F_vs_rolling_F"][k] for k in ("larger","smaller","equal")),1168)

    def test_decomposition(self):
        summary = load("results.json")["summary"]
        for band,total in (("all",1168),("previously_outside",895)):
            for mode,values in summary["waterfall"][band].items():
                self.assertEqual(sum(values.values()),total)
                local = summary["ceilings"][band][mode]
                x = total
                for reason,section,rule in (
                    ("outside","catalog","any"),("too_many_sentences","catalog","sentences"),
                    ("words_after_sentence_limit","catalog","both"),("pool_miss","pool","both"),
                    ("lock_miss","protected","both")):
                    x -= values.get(reason,0)
                    self.assertEqual(x,local[section][rule])
                self.assertEqual(x-values.get("selection_miss",0),values.get("hit",0))
            for mode,values in summary["ceilings"][band].items():
                for section,v in values.items():
                    self.assertTrue(v["both"]<=min(v["sentences"],v["words"]))
                    self.assertTrue(max(v["sentences"],v["words"])<=v["any"])
        hits = {"direct0":summary["direct0"]["hits"]}
        for mode,v in summary["configurations"].items():
            self.assertEqual(v["methods"]["keep.strict"]["loses_protected_paragraphs"],0)
            for m,method in v["methods"].items():
                tag = mode+"."+m
                hits[tag] = method["hits"]
                self.assertEqual(method["hits"],sum(x[tag] for x in summary["hits_by_origin"].values()))
        for label,c in summary["paired"].items():
            a,b = label.split(" minus ")
            self.assertEqual(hits[a]-hits[b],c["net"])
            self.assertEqual(c["win"]-c["loss"],c["net"])
            self.assertEqual(round(c["net"]*100/1168,6),c["pp"])

    def test_added_analysis(self):
        a = load("carry.json")
        for n,v in a["sources"].items():
            self.assertEqual(seal["digest"](HERE/n),v)
        self.assertEqual(a["n"],1168)
        self.assertEqual(a["predictions"],1193)
        self.assertEqual(a["paired"]["carry minus fixed"]["loss"],0)
        c = a["slack"]
        self.assertLessEqual(a["hits"]["carry"],c["ceiling"])
        self.assertLessEqual(c["did_add"],c["can_add"])
        for unit in ("sentences","words"):
            self.assertGreaterEqual(c["before_"+unit],c["after_"+unit])
            self.assertGreaterEqual(c["after_"+unit],0)


if __name__=="__main__":
    unittest.main()
