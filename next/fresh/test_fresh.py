"""Portable controls without any data, vectors, downloads or trained trees."""
from __future__ import annotations
from dataclasses import replace
import unittest
import numpy as np
from source import library,contexts
from inputs import Active,ft,sentence_rows
from predict import feature_sets,redacted,decode,NAMES,Prediction
from experiment import truth,evaluate_one,paired


class Guard(dict):
    def __getitem__(self,k):
        if k in ("answers","labels","score","prevEvidence","has_answer","seedArticle"):
            raise AssertionError("unexpected field: "+k)
        return super().__getitem__(k)


class Toy:
    def __init__(self,columns):
        self.columns=columns

    def score(self,x):
        assert x.shape[1]==self.columns
        return np.maximum(1,np.rint(100+10*x[:,0]+17*x[:,1]+x[:,5])).astype(np.int64)


def example():
    # Different original paragraphs with identical bodies are not interchangeable.
    pool={f"Document {i//2}:{1+2*i}":(f"Document {i//2}","First sentence. Second story. Third text. Last sentence.")
          for i in range(13)}
    docs,entries=sentence_rows(pool)
    ranks={pid:1 if i<10 else 3 for i,pid in enumerate(docs)}
    random=np.random.default_rng(81)
    texts=("First","story","Second","Third","Last")
    lookup={t:random.uniform(-1,1,size=7) for t in texts}
    vectors=random.uniform(-1,1,size=(len(entries),7))
    return docs,entries,ranks,vectors,texts,lookup


class Controls(unittest.TestCase):
    def test_public_fields_and_turn_alignment(self):
        d={"c":Guard(turns=[Guard(context=["start"]),Guard(context=["start","answer","next"])])}
        c=contexts(d)
        entries=[]
        for (cid,t),v in c.items():
            entries.append(Guard(conv_id=cid,turn_id=str(t),question=" [SEP] ".join(v),
                ctxs=[Guard(id=f"Book:{j}",title="Book [SEP] A",text=repr("not an answer")) for j in range(100)]))
        docs,first=library(entries,c)
        self.assertEqual(len(docs),100)
        self.assertEqual(set(first.values()),{1})
        entries[0]["question"]="mismatch"
        with self.assertRaises(AssertionError):
            library(entries,c)

    def test_no_future_or_merging(self):
        docs,entries,ranks,vectors,texts,lookup=example()
        lib=Active(docs,entries,ranks,vectors,1)
        self.assertEqual(lib.info["original_paragraphs"],10)
        self.assertEqual(lib.info["sentences"],40)
        self.assertEqual(len(set(lib.keys)),40)
        again=vectors.copy()
        again[40:]=999
        lib2=Active(docs,entries,ranks,again,1)
        self.assertTrue(np.array_equal(lib.vectors,lib2.vectors))
        for p,q in zip(feature_sets(lib,texts,lookup),feature_sets(lib2,texts,lookup)):
            self.assertTrue(np.array_equal(p["x"],q["x"]))
            ids=p["ids"]
            for i,(start,end) in enumerate(p["rows"]):
                seq=[lib.keys[k] for k in ids[start:end+1]]
                self.assertTrue(len(set(pid for pid,j in seq))==1)
                self.assertEqual(list(range(seq[0][1],seq[-1][1]+1)),[j for pid,j in seq])
                self.assertEqual(p["x"][i,0],len(seq))

    def test_equivalence_to_original_prefix_and_selection(self):
        docs,entries,ranks,vectors,texts,lookup=example()
        lib=Active(docs,entries,ranks,vectors,3)
        for visible in (texts,redacted(texts)):
            fast=feature_sets(lib,visible,lookup)
            context=ft.Context(lib.index)
            history=np.zeros(7)
            for i,s in enumerate(visible):
                history*=.5
                if s is not None:
                    history+=lookup[s]
                if i%2:
                    context.add(False,"" if s is None else s)
                else:
                    context.supply_semantic_queries(*np.vstack((lookup[s],history))@lib.vectors.T)
                    old,new=context.add(True,s)
            old["x"]=old["x"][:,:79]
            for cached,repeated in zip(fast,(old,new)):
                for key in ("x","ids","run","rows","cap"):
                    np.testing.assert_array_equal(cached[key],repeated[key])
            trees=[(Toy(d),Toy(d)) for d in (79,113)]
            ours=decode(lib,fast,trees)
            f=old["selected"][list(ft.BASE).index("F")]
            oracle,words,_=ft.answer((old,new,f,f),lib.index,trees)
            for b,row in enumerate(ours):
                expected=[frozenset(lib.keys[i] for i in part) for part in oracle[b]]
                self.assertEqual(list(row.selections[:8]),expected[:8])
                self.assertEqual(list(row.costs[:8]),words[b][:8])
                self.assertEqual(row.selections[NAMES.index("F")],expected[-1])

    def test_missing_paragraph_and_or(self):
        def evidence(pid):
            return dict(passage_id=pid,passage_text="Alpha. Longer answer.")
        a,b=evidence("Same:1"),evidence("Same:3")
        x=dict(labels=[dict(evidence=[a,b,a]),dict(evidence=[]),dict(evidence=[b])])
        refs=truth({"c":dict(turns=[{},x])})["c",2]
        self.assertEqual(len(refs),2)
        two=frozenset({("Same:3",0),("Same:3",1)})
        row=Prediction(3,(two,)*len(NAMES),(3,)*len(NAMES),(two,two))
        got,ok=evaluate_one(row,refs,{"Same:3":1},1)
        self.assertTrue(all(got) and all(ok))
        # An impossible reference cannot be truncated to a reachable subset.
        rest={g:t for g,t in refs.items() if len(g)==4}
        got,ok=evaluate_one(row,rest,{"Same:3":1},1)
        self.assertFalse(any(got) or any(ok))
        one=frozenset({("Same:3",0)})
        row=replace(row,selections=(one,)*len(NAMES),limit=2)
        got,ok=evaluate_one(row,refs,{"Same:3":1},1)
        self.assertFalse(any(got))
        self.assertEqual(ok,[True,False,False,False,False])

    def test_cluster_bootstrap(self):
        delta=np.asarray([1,0,-1,1,1,-1])
        ids=["a","a","b","c","c","c"]
        answer=paired(delta,ids)[0]
        draws=np.random.Generator(np.random.PCG64(20261216)).integers(0,3,(10000,3))
        totals=np.array([1,-1,1])[draws].sum(1)
        counts=np.array([2,1,3])[draws].sum(1)
        self.assertEqual(answer["ci_dialog"],np.percentile(100*totals/counts,[2.5,97.5]).round(6).tolist())
        self.assertEqual((answer["win"],answer["loss"],answer["net"]),(3,2,1))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    unittest.main(verbosity=2)
