"""No raw data or model files required."""
import unittest
from unittest.mock import patch
from types import SimpleNamespace
import numpy as np
import prepare_blank as work


class TestBlank(unittest.TestCase):
    def test_cache_masking(self):
        q = SimpleNamespace(utterances=["first","hidden","second","other"],
            prefixes=[(0,0,(0,)),(0,2,(0,1,2)),(1,1,(3,2))])
        t0 = [{"role":"user","utterance":"first"},{"role":"agent"},
              {"role":"user","utterance":"second"}]
        t1 = [{"role":"agent"},{"role":"user","utterance":"second"}]
        records = ["test"],[("test",t0),("test",t1)],q
        vecs = np.array([[1.,2.],[999.,999.],[3.,4.],[-999.,-999.]])
        with patch.object(work,"input_streams",return_value=records),patch.object(work,"load_matrix",return_value=vecs):
            _,_,ids,enc = work.user_rows("train")
        self.assertEqual(ids,{(0,0):0,(0,2):1,(1,1):1})
        np.testing.assert_array_equal(enc,[[1.,2.],[3.,4.]])
        v = list(work.visible_vectors(work.redact(t0),0,ids,enc))
        np.testing.assert_array_equal(v[0][2],[1.,2.])
        np.testing.assert_array_equal(v[1][2],[3.25,4.5])
        v = list(work.visible_vectors(work.redact(t1),1,ids,enc))
        np.testing.assert_array_equal(v[0][2],[3.,4.])

    def test_future_questions_cannot_alter_prefix(self):
        ids = {(0,0):0,(0,3):1,(0,4):2}
        data = np.array([[.2,.8],[.5,.3],[12.,24.]])
        stream = ["A",None,None,"B","C"]
        a = list(work.visible_vectors(stream,0,ids,data))
        data[2] *= -10000
        b = list(work.visible_vectors(stream,0,ids,data))
        np.testing.assert_array_equal(a[1][2],b[1][2])
        np.testing.assert_allclose(b[1][2],data[1]+.125*data[0])

    def test_batch_boundaries(self):
        q = np.arange(200,dtype=float).reshape(100,2)
        passages = np.array([[1.,2.],[3.,4.],[5.,6.]])
        ids = {(0,i):i for i in range(100)}
        items = list(work.scores([(0,["u"]*100)],ids,q,passages))
        self.assertEqual(len(items),100)
        rolling = np.zeros(2)
        for j,(key,a,b) in enumerate(items):
            rolling = rolling*.5+q[j]
            self.assertEqual(key,(0,j))
            np.testing.assert_allclose(a,passages@q[j])
            np.testing.assert_allclose(b,passages@rolling)


if __name__=="__main__":
    unittest.main()
