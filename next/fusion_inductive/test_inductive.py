"""In-memory exclusion tests. Only the final audit reads saved aggregate files."""
import json
from unittest import TestCase, main
from unittest.mock import patch

import numpy as np

import build_inductive as training


class Guard:
    def __getitem__(self,key):
        raise AssertionError("Held-out data was accessed during source-only feature construction.")

    def __iter__(self):
        raise AssertionError("Held-out data was iterated during source-only feature construction.")

    def items(self):
        raise AssertionError("Held-out documents entered the training index.")


def fixture(name):
    spans={str(i):{"start_sp":str(2*i),"end_sp":str(2*i+1),"text_sp":f"{name} {i}"} for i in range(10)}
    docs={name:{"title":name,"spans":spans}}
    turns=[{"role":"user","utterance":name+"0"},{"role":"agent","utterance":name+"1"},
           {"role":"user","utterance":name+"2"},{"role":"agent","utterance":name+"3"}]
    return docs,[{"turns":turns}]


class Checks(TestCase):
    def test_no_target_domain_access(self):
        for held in range(4):
            names=list("abcd")
            docs={}
            chats={}
            pkeys={}
            qkeys={}
            for i,name in enumerate(names):
                if i==held:
                    docs[name]=Guard()
                    chats[name]=Guard()
                    continue
                docs[name],chats[name]=fixture(name)
                for j in range(10):
                    pkeys[training.text_hash(json.dumps((name,name,str(j))))]=i*10+j
                for j in range(3):
                    qkeys[training.text_hash(name+str(j))]=i*3+j

            def check_project(rows,sequence,path):
                keys=list(sequence)
                self.assertEqual(set(keys),set(rows))
                return np.zeros((len(keys),384))

            with patch.object(training,"project",side_effect=check_project):
                _,index,dialogs,prefixes,p,q=training.source_only(held,docs,chats,pkeys,qkeys)
            self.assertEqual(index.n,30)
            self.assertEqual((len(dialogs),len(p),len(q)),(3,30,9))
            self.assertEqual(len(prefixes.prefixes),6)
            self.assertTrue(all(k[0]!=names[held] for k in index.keys))
            self.assertNotIn(names[held],index.weight)

    def test_utterance_weights(self):
        prefixes=training.visible_queries([[("user","a"),("agent","b"),("user","c"),("agent","unused")]])
        p=np.eye(384)[:4]
        q=np.eye(384)[:3]
        output=list(training.semantic(prefixes,p,q))
        self.assertEqual(prefixes.utterances,["a","b","c"])
        np.testing.assert_allclose(output[1][2],[0,0,1,0])
        np.testing.assert_allclose(output[1][3],[.25,.5,1,0])

    def test_aggregate_check(self):
        report=training.read(training.HERE/"results.json")
        labels=[]
        deltas=[]
        for f in range(4):
            with np.load(training.FUSION/f".cache/validation_{f}_X.npz",allow_pickle=False) as z:
                labels.extend(z["meta"][:,:2])
            with np.load(training.CACHE/f"predictions_{f}.npz",allow_pickle=False) as p:
                differences=p["X_hits"]-p["O_hits"]
                deltas.extend(differences[:,[0,4]])
        self.assertEqual(len(labels),3766)
        for column,tag in enumerate(("ci95_dialogue","ci95_docset")):
            labels_array=np.array(labels)[:,column]
            unique=np.unique(labels_array)
            ids=np.searchsorted(unique,labels_array)
            agg=np.array([np.bincount(ids),np.bincount(ids,weights=np.array(deltas)[:,0]),
                          np.bincount(ids,weights=np.array(deltas)[:,1])]).T
            rng=np.random.Generator(np.random.PCG64(20261216))
            draws=[]
            for _ in range(100):
                selected=rng.integers(len(unique),size=(100,len(unique)))
                f=np.bincount((selected+np.arange(100)[:,None]*len(unique)).ravel(),
                              minlength=100*len(unique)).reshape(100,-1)
                s=f@agg
                draws.extend(s[:,1:]*100/s[:,[0]])
            ci=np.percentile(draws,[2.5,97.5],axis=0).T.round(6).tolist()
            for j,budget in enumerate(("ten","cap_F_words")):
                target=report[budget]["contrasts"]["X.D_vs_O.D"]
                self.assertEqual(ci[j],target[tag])
                self.assertEqual(int(np.array(deltas)[:,j].sum()),target["net"])


if __name__=="__main__":
    main()
