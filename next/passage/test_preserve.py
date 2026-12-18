"""Check the isolated, standard library repair on every small partition and candidate mask."""
from itertools import product
import json
from pathlib import Path
from random import Random
import sys
import unittest

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from preserve import repair,sparse,solve


def brute(rows,k,b,add,keep):
    best=None
    for flags in product([0,1],repeat=len(rows)):
        chosen=[i for i,t in enumerate(flags) if t]
        if keep and any(item[4] and not flags[j] for j,item in enumerate(rows)):
            continue
        if not add and any(not rows[i][3] for i in chosen):
            continue
        size,words,score=(sum(rows[i][q] for i in chosen) for q in range(3))
        if size>k or b is not None and words>b:
            continue
        order=score,-size,-words,-sum(1<<i for i in chosen)
        if best is None or order>best[0]:
            best=order,(chosen,score,size,words)
    return None if best is None else best[1]


class Verify(unittest.TestCase):
    def test_example(self):
        sample=json.loads((HERE/"example.json").read_bytes())
        result=repair(sample)
        self.assertEqual(result["protected"],["guide-1"])
        self.assertEqual(result["chosen"],["guide-1","guide-4"])
        self.assertEqual(result["selected_sentences"],4)
        self.assertEqual(result["selected_words"],57)
        self.assertEqual(result["added_outside_candidates"],0)

    def test_partition_guarantee(self):
        tests=groups=0
        for n in range(1,7):
            for breaks in product([False,True],repeat=n-1):
                end=[i+1 for i,b in enumerate(breaks) if b]+[n]
                fragments=[range(i,j) for i,j in zip([0]+end,end)]
                for status in product(range(3),repeat=n):
                    # 0 absent, 1 in the candidate pool, 2 actually selected.
                    items=[dict(id=str(i),words=[j%3 for j in p],score=(5*i+n)%7,
                         candidate=[z+1 for z,j in enumerate(p) if status[j]],
                         selected=[z+1 for z,j in enumerate(p) if status[j]==2]) for i,p in enumerate(fragments)]
                    z=repair(dict(paragraphs=items))
                    old=sum(1<<i for i,p in enumerate(fragments) if all(status[j]==2 for j in p))
                    new=sum(1<<int(v) for v in z["chosen"])
                    assert old&~new==0
                    assert not z["added_outside_candidates"]
                    assert z["selected_sentences"]<=z["previous_sentences"]
                    assert z["selected_words"]<=z["previous_words"]
                    assert all(status[j] for i,p in enumerate(fragments) if (new>>i)&1 for j in p)
                    for required in range(1,1<<len(fragments)):
                        groups+=1
                        if not required&~old:
                            assert not required&~new
                    tests+=1
        print("strict partition cases",tests,"possible complete reference unions",groups,flush=True)

    def test_sparse_choice(self):
        rng=Random(20261216)
        checked=0
        for _ in range(225):
            rows=[]
            for i in range(rng.randrange(0,9)):
                available=bool(rng.randrange(4))
                rows.append((rng.randrange(1,5),rng.randrange(12),rng.randrange(7),
                             available,available and not rng.randrange(5)))
            k=rng.randrange(11)
            cap=rng.choice([None,0,5,17,32])
            for add,keep in product([False,True],repeat=2):
                exact=brute(rows,k,cap,add,keep)
                if exact is None:
                    with self.assertRaises(ValueError):
                        solve(rows,k,cap,supplement=add,keep=keep)
                else:
                    self.assertEqual(solve(rows,k,cap,supplement=add,keep=keep),exact)
                checked+=1
        print("independent exhaustive scheduling checks",checked,flush=True)

    def test_limits_supplement_and_missing(self):
        rows=[dict(id="q",words=[2,2,2],candidate=[1],selected=[1],score=7),
              dict(id="r",words=[0],candidate=[],selected=[],score=99)]
        record=dict(paragraphs=rows,max_sentences=3,max_words=6)
        self.assertFalse(repair(record)["chosen"])
        self.assertFalse(repair(record,limits=True)["chosen"])
        self.assertFalse(repair(record,supplement=True)["chosen"])
        r=repair(record,supplement=True,limits=True)
        self.assertEqual(r["chosen"],["q"])
        self.assertEqual(r["added_outside_candidates"],2)
        self.assertEqual(repair(dict(paragraphs=[]))["chosen"],[])
        rows[0].update(candidate=[1,2,3],selected=[1,2,3])
        with self.assertRaises(ValueError):
            repair(dict(record,max_sentences=2),limits=True)
        self.assertEqual(repair(record)["protected"],["q"])

    def test_validation(self):
        item=dict(id="P",words=[2],candidate=[1],selected=[1],score=1)
        cases=[dict(id=""),dict(words=[]),dict(words=[-1]),dict(score=True),dict(candidate=[]),
               dict(selected=[0]),dict(candidate=[1,1]),dict(selected=[True]),dict(title="oops")]
        for extra in cases:
            with self.assertRaises(ValueError):
                repair(dict(paragraphs=[{**item,**extra}]))
        with self.assertRaises(ValueError):
            repair(dict(paragraphs=[item,item]))
        with self.assertRaises(ValueError):
            repair(dict(paragraphs=[item]),limits=True)

    def test_the_converse_and_scope(self):
        # Two 2-sentence blocks. Only {1,2} is complete; dropping it can lose
        # a valid single-block label. Swapping the partial sentence can disturb
        # a sentence-level label even though every complete block is retained.
        old={1,2,3}
        damaged={2,3,4}
        changed={1,2,4}
        blocks=[{1,2},{3,4}]
        self.assertTrue(blocks[0]<=old and not blocks[0]<=damaged)
        self.assertTrue(all(not b<=old or b<=changed for b in blocks))
        self.assertTrue({3}<=old and not {3}<=changed)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    unittest.main(verbosity=2)
