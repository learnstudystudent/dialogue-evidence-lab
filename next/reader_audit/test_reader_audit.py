"""Synthetic adversarial cases only. No checkpoint, corpus, caches or GPU."""
import ast
import copy
from fractions import Fraction
import math
from pathlib import Path
import random
import sys
from types import SimpleNamespace
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import independent as io
import verify as v
import audit_logits as au
import numpy as np
sys.path.insert(0,str(io.READER))
import reader_core as core


class Character:
    bos_token_id,eos_token_id = 0,2
    def __call__(self,text,**kwargs):
        return dict(input_ids=[ord(ch)+3 for ch in text],
                    offset_mapping=[(i,i+1) for i in range(len(text))])


def naive(start,end,meta):
    spans = []
    for i,a in enumerate(meta):
        for j in range(i,min(i+64,len(meta))):
            b = meta[j]
            if a is None or b is None or a[0]!=b[0]:
                continue
            spans.append((float(start[i])+float(end[j]),-a[3],-b[3],a[0],a[1],b[2]))
    first = max(spans,default=None)
    return first,len(spans),sum(x[0]==first[0] for x in spans)


class Diagnostic(unittest.TestCase):
    def test_prediction_replay_without_model(self):
        toy = SimpleNamespace(windows=core.windows,best_span=core.best_span)
        def infer(runtime,jobs):
            for k,tok,length,meta in sorted(jobs,key=lambda z:len(z[1])):
                left = np.zeros(len(meta)+1)
                right = np.zeros(len(meta)+1)
                # A huge padding position must not survive the metadata bounds.
                left[-1] = right[-1] = 1000
                yield k,toy.best_span(left,right,meta)
        toy.infer = infer
        groups = [("Q",[],[None,0,0,0]),("Q",["x"*511],[[0,0,1],2,0,584]),
                  ("Q",["  ","abcd"],[[1,0,1],1,0,12])]
        counts = v.Counter()
        au.replay_batch(toy,(None,Character()),groups,counts)
        self.assertEqual(counts["windows"],3)
        self.assertEqual(counts["window_ties"],3)
        self.assertEqual(counts["cross_window_ties"],1)
        self.assertEqual(sum(c for k,c in counts.items() if k.endswith("disagreement")),0)
        self.assertIs(toy.best_span,core.best_span)

    def test_chopped_and_no_text(self):
        for qsize in (0,1,95,96,97,317):
            cap = 508-min(qsize,96)
            for n in (0,1,63,64,cap-1,cap,cap+1,cap*2-63,cap*2-62,1983):
                windows = list(core.windows(Character(),"q"*qsize,["p"*n]))
                count,cut,volume,room,step = v.dimensions(qsize,n)
                self.assertEqual(len(windows),count)
                self.assertEqual(sum(len(z[0]) for z in windows),volume)
                for w,(tokens,start,meta,flag) in enumerate(windows):
                    self.assertEqual(start,min(qsize,96)+3)
                    self.assertEqual(tokens[:start],[0]+[ord("q")+3]*(start-3)+[2,2])
                    self.assertEqual(tokens[-1],2)
                    self.assertEqual(cut,int(flag))
                    self.assertLessEqual(len(tokens),512)
                    self.assertEqual([m[3] for m in meta],list(range(step*w,min(n,step*w+room))))
                # Every longest legal span is covered, hence so is every shorter prefix.
                for i in range(n):
                    self.assertTrue(any(k*step<=i and min(n,i+64)<=k*step+room for k in range(count)))
        self.assertEqual(v.verify_position([],[],240,[None,0,0,0]),"")
        self.assertEqual(v.metric("",["ans"]),(0.,0.))
        with self.assertRaises(AssertionError):
            v.verify_position(["x"],[[(0,1)]],1,[None,1,0,6])

    def test_exhaustive(self):
        rng = random.Random(4731)
        for n in (0,1,2,3,63,64,65,70,171,399,505):
            for case in range(18):
                a,b = [np.array([rng.randint(-4,4) for _ in range(n)],dtype=np.float32)
                       for __ in range(2)]
                meta = [(j//112 if case%2 else 0,j//2,1+j//2,j+80)
                        if case and (case%3 or rng.random()>.18) else None for j in range(n)]
                expected = naive(a,b,meta)
                self.assertEqual(expected,au.exhaustive(a,b,meta))
                self.assertEqual(expected[0],core.best_span(a,b,meta))
        self.assertIsNone(au.winner([None,None]))
        candidates = [(6.,-4,-6,0,3,8),None,(6.,-4,-5,0,3,5),(6.,-2,-8,0,2,9)]
        self.assertEqual(au.winner(candidates),candidates[-1])

    def test_known_float_collapse(self):
        # A deliberate example of a limitation in the frozen deque, not corpus evidence.
        l = np.array([0,1e-20],dtype=np.float32)
        r = np.array([-1,1],dtype=np.float32)
        m = [(0,0,1,0),(0,2,3,1)]
        actual = core.best_span(l,r,m)
        first,_,ties = au.exhaustive(l,r,m)
        self.assertEqual(ties,2)
        self.assertEqual(first,naive(l,r,m)[0])
        self.assertEqual(first[0],actual[0])
        self.assertEqual(first[4],0)
        self.assertEqual(actual[4],2)

    def test_sufficient_bound(self):
        rng = random.Random(81)
        for separation in range(29):
            for _ in range(60):
                exp = rng.randint(-120,95)
                def draw(e):
                    mantissa = rng.randrange(2**23,2**24)*rng.choice((-1,1))
                    return float(np.float32(math.ldexp(mantissa,e-23)))
                x,y = draw(exp),draw(exp+separation)
                self.assertEqual(Fraction(x+y),Fraction(x)+Fraction(y))

    def test_fragments_and_characters(self):
        raw = "  Blue?  Apricot! \n Tea. Pear  "
        other = "🧭  Café. Word."
        items = [("A","",raw,[],{}),("B","",other,[],{})]
        book = io.Index(items)
        self.assertEqual(book.parts([0,1,3,4]),["Blue?  Apricot!","Pear","🧭  Café."])
        self.assertEqual(book.parts([]),[])
        for mask in ([-1],[1,1],[1,0],[True]):
            with self.assertRaises(AssertionError):
                book.parts(mask)
        spans = [[(0,1),(0,1),(1,2),(2,3),(3,7),(7,8)]]
        self.assertEqual(v.verify_position(["🧭  Café."],spans,1,[[0,3,7],1,0,11]),"Café")
        for p in ([0,2,7],[0,3,6],[1,3,7],[0,7,3],[0,-1,7]):
            with self.assertRaises(AssertionError):
                v.verify_position(["🧭  Café."],spans,1,[p,1,0,11])
        a = ["x"*65]
        pos = [[(i,i+1) for i in range(65)]]
        with self.assertRaises(AssertionError):
            v.verify_position(a,pos,1,[[0,0,65],1,0,70])
        self.assertEqual(v.verify_position(a,pos,1,[[0,1,65],1,0,70]),"x"*64)
        info = list(core.windows(Character(),"q",["Wind","Rail"]))
        m = info[0][2]
        self.assertIsNone(m[4])
        # High endpoints in two different fragments cannot form an answer.
        scores = [8,0,0,0,1000,0,0,0,0],[0,0,0,0,1000,0,0,0,9]
        self.assertEqual(au.exhaustive(*scores,m)[0][0],9)

    def test_language(self):
        rng = random.Random(4)
        language = ["The ","a","An","—","é","'","?","!","中","the","word","\t","\r\n","_",",","　"]
        for _ in range(1500):
            raw = "".join(rng.choices(language,k=rng.randrange(1,12)))
            self.assertEqual(v.normal(raw),core.normalize(raw))
        for raw,refs in [("yy",["a yy","no"]),("",["the","a"]),("a",["a","A"]),
                         ("?",["!","?"]),("word word",["word","word three"]),("an",["a"])]:
            self.assertEqual(v.metric(raw,refs),core.metrics(raw,refs))
        self.assertEqual(v.metric("word word",["word"]),(2/3,0.))
        self.assertEqual(v.metric("word two",["two word"]),(1.,0.))

    def test_empty_ties_and_clusters(self):
        # Four questions in three dialogs. Empty outputs must stay in the denominator.
        rows = []
        for d,x,y in ((0,0,0),(0,1,0),(1,0,1),(2,1,1)):
            answers = ["ok" if y else "","ok" if x else "","",""]
            scores = [v.metric(a,["ok"]) for a in answers]
            notes = [[int(bool(a)),0,3*len(a),int(not a),0] for a in answers]
            rows.append((d,[y,x,0,0],[1,1,1,1],scores,notes))
        out = v.aggregate(rows)
        pair = out["paired"]["X.D minus O.D"]
        self.assertEqual(out["models"]["X.D"]["F1"],50)
        self.assertEqual(out["models"]["X.D"]["empty"],2)
        self.assertEqual(pair["F1"]["tie"],2)
        self.assertEqual(pair["F1"]["delta"],0)
        self.assertEqual(pair["F1"]["ci95"],[-100.,50.])
        self.assertEqual(pair["coverage"]["new_only"]["F1_contribution"],25)
        self.assertEqual(pair["coverage"]["old_only"]["F1_contribution"],-25)
        self.assertEqual(out["dialogs"],3)

    def test_quac_filter(self):
        valid = dict(text="Tea",answer_start=0)
        invalid = [dict(text="Tea",answer_start=1),dict(text="CANNOTANSWER",answer_start=0)]
        entries = [{},dict(answers=[valid,dict(text="Cake",answer_start=5),*invalid],
                           orig_answer=dict(text="Ignore",answer_start=0))]
        book = io.Index([("","","Tea. Cake.",["",""],entries)])
        gs,refs = v.labels("quac",book,0,1,v.Counter())
        self.assertEqual(len(gs),2)
        self.assertEqual(refs,["Tea","Cake"])
        self.assertEqual(v.metric("cake",refs),(1.,1.))

    def test_coqa_filter(self):
        a = dict(turn_id=2,input_text="A map.",span_text="map",span_start=4,span_end=7)
        no_reason = dict(turn_id=2,input_text="MAP!",span_text="",span_start=-1,span_end=-1)
        obj = dict(questions=[{},dict(turn_id=2)],answers=[{},a],
                   additional_answers={str(i):[{},copy.deepcopy(z)] for i,z in enumerate([a,a,no_reason])})
        def check(x,body="The map. The sun."):
            book = io.Index([("","",body,["",""],x)])
            return v.labels("coqa",book,0,1,v.Counter())[1]
        self.assertEqual(check(obj),["A map."])
        self.assertFalse(check(obj,"The map. The map."))
        for patch in (dict(input_text="no"),dict(input_text="unknown"),dict(turn_id=1),
                      dict(span_start=13,span_end=16,span_text="sun"),dict(span_start=2)):
            altered = copy.deepcopy(obj)
            altered["additional_answers"]["1"][1].update(patch)
            self.assertFalse(check(altered))
        del obj["additional_answers"]["1"]
        self.assertFalse(check(obj))

    def test_input_surface(self):
        tree = ast.parse((io.READER/"compare.py").read_bytes())
        predict = next(f for f in tree.body if getattr(f,"name",None)=="predictions")
        names = {n.value for n in ast.walk(predict) if isinstance(n,ast.Constant) and type(n.value)==str}
        self.assertFalse(names&{"orig_answer","answers","span_text","labels","additional_answers","rationale"})
        calls = [p for p in ast.walk(predict) if isinstance(p,ast.Call)
                 and isinstance(p.func,ast.Attribute) and ast.unparse(p.func)=="jobs.append"]
        self.assertEqual(len(calls),1)
        self.assertEqual(ast.unparse(calls[0].args[0]),"(items[d][1][t], materialize(corp, ids))")
        self.assertEqual(set(core.NAMES),set(io.METHODS))


if __name__=="__main__":
    unittest.main()
