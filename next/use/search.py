"""Run the research reranker on a local ordered English corpus or on MultiDoc2Dial.

Usage: python -B search.py example.json --model fusion --device auto
No input text is sent online. The model file and the E5 weights must already
be present locally. Prepare them as documented before starting this process.
"""
from __future__ import annotations
import argparse
from pathlib import Path
import json
import sys
from contextlib import redirect_stdout
from trees import CACHE,ROOT,Ensemble

sys.path[:0] = [str(ROOT/"minimax"),str(ROOT/"fusion"),str(ROOT/"decision"),str(ROOT/"dense")]
import numpy as np
import retrieve
from minimax import Endpoints,minimize
from packing import _pack, _individual, validated,objective
from threadpoolctl import threadpool_limits


def doc_entries(documents):
    seen = set()
    for d in documents:
        key,title,spans = d["id"],d["title"],d["spans"]
        if not isinstance(key,str) or not key or key in seen or not isinstance(title,str):
            raise ValueError("document id must be a unique, nonempty string, and title must be text")
        if not isinstance(spans,list) or not spans or any(not isinstance(s,str) or not s.strip() for s in spans):
            raise ValueError("provide a nonempty, ordered list of English strings")
        seen.add(key)
        for j,s in enumerate(spans,1):
            yield (key,j),j,title,s


def components(ids,model):
    out = []
    for j in ids:
        meta = model.entries[int(j)]
        out.append(dict(document=meta[0][-2],section_position=int(model.idx.pos[j])+1,
                        title=meta[2],text=meta[3],words=int(model.idx.words[j])))
    return out


class Retriever:
    def __init__(self,documents=None,model="lexical",device="auto"):
        if model not in ("lexical","fusion"):
            raise ValueError("model must be lexical or fusion")
        self.mode = model
        self.g = Ensemble(CACHE/f"{model}_g.npz")
        self.i = Ensemble(CACHE/f"{model}_i.npz")
        if documents is None:
            entries = retrieve.md2d_entries(retrieve.data("doc")["doc_data"])
        else:
            entries = doc_entries(documents)
        self.entries = sorted(entries)
        if len(self.entries)<20:
            raise ValueError("the fixed global top-20 feature extractor requires 20 or more spans")
        self.idx = retrieve.Index(self.entries)
        self.encoder = None
        if model=="fusion":
            from features import Context
            import encoder
            from fetch import MODEL
            if not (MODEL/"model.safetensors").is_file():
                raise FileNotFoundError("prepare the pinned E5 model using dense/fetch.py first")
            self.encoder = encoder.Encoder(device)
            if documents is None:
                from fusion_data import load_matrix
                text = [t+" "+p for _,_,t,p in self.entries]
                self.embeddings = load_matrix("passages",text,"passage",ROOT/"dense/.cache")
            else:
                self.embeddings = self.encoder.encode([t+" "+p for _,_,t,p in self.entries],kind="passage")
            self.embeddings = self.embeddings.astype(np.float64)
        else:
            Context = retrieve.Context
        self.context = Context

    def prepare(self,history):
        if (not history or history[-1].get("role")!="user" or any(
                t.get("role") not in ("user","agent") or not isinstance(t.get("text"),str)
                or not t["text"].strip() for t in history)):
            raise ValueError("pass a visible history of user/agent turns ending with a user question")
        ctx = self.context(self.idx)
        if self.encoder is not None:
            emb = self.encoder.encode([t["text"] for t in history],kind="query").astype(np.float64)
            accum = np.zeros(emb.shape[1])
        # Previous turns update lexical and semantic history. Only the last user
        # turn requires expansion. Earlier user decisions are never used as clues.
        for j,t in enumerate(history):
            if self.encoder is not None:
                accum *= .5
                accum += emb[j]
            if j<len(history)-1:
                if t["role"]=="agent":
                    ctx.add(False,t["text"])
                else:
                    ctx.round += 1
                    a = self.idx.score(t["text"])
                    ctx.b *= .5
                    ctx.b += a
                    ctx.h += a
            else:
                if self.encoder is not None:
                    with threadpool_limits(limits=4,user_api="blas"):
                        ea,eb = np.stack((emb[j],accum))@self.embeddings.T
                    ctx.supply_semantic_queries(ea,eb)
                    return ctx.add(True,t["text"])[1]
                return ctx.add(True,t["text"])

    def choose(self,p,mode="joint",max_items=10,max_words=None,max_nodes=500,show_witness=False):
        if type(max_items) is not int or max_items<0:
            raise ValueError("invalid item budget")
        limit = p["cap"] if max_words is None else max_words
        if type(limit) is not int or limit<0:
            raise ValueError("invalid word budget")
        ids,runs = p["ids"],p["run"]
        wc = self.idx.words[ids]
        g = self.g.score(p["x"])
        single = self.i.score(p["x"][p["x"][:,0]==1])
        w = np.zeros((len(ids),3),dtype=np.int64)
        w[np.arange(3)<runs[:,None]] = g
        law = Endpoints.from_joint(w,np.r_[runs[1:]==1,True])
        if not law.total:
            raise ValueError("all weights are zero; abstain")
        _,c,k,b = validated(w,wc,max_items,limit)
        extra = {}
        if mode=="joint":
            x,_ = _pack(w,c,k,b)
        elif mode=="item":
            x,_ = _individual(single,c,k,b)
        elif mode=="robust":
            res = minimize(law,wc,max_items,limit,max_nodes=max_nodes)
            x = res.selected
            extra.update(proven_optimal=res.closed,regret_lower=res.lower,regret_upper=res.optimum,nodes=res.nodes)
        elif mode=="maximin":
            x,_ = law.maximin(wc,max_items,limit)
        else:
            raise ValueError("unknown rule")
        assert x.sum()<=max_items and wc[x].sum()<=limit
        cert = law.regret(x,wc,max_items,limit)
        answer = dict(model=self.mode,policy=mode,pool=len(ids),max_items=max_items,
            max_words=limit,words=int(wc[x].sum()),selected=components(ids[x],self),
            score_units=dict(total=law.total,nominal=objective(w,x),range=list(law.bounds(x)),
                             worst_regret=cert.regret,**extra),
            normalized_regret=round(cert.regret/law.total,10))
        if show_witness:
            answer["witness"] = dict(
                ordered_pool=[dict(document=self.entries[j][0][-2],section_position=int(self.idx.pos[j])+1)
                              for j in ids],
                start=law.s.tolist(),end=law.e.tolist(),break_after=(np.flatnonzero(runs[1:]==1)+1).tolist(),
                selected_rows=(np.flatnonzero(x)+1).tolist(),rival_rows=(np.flatnonzero(cert.rival)+1).tolist(),
                selected_score=objective(cert.witness,x),rival_score=objective(cert.witness,cert.rival),
                cost=wc.tolist(),
                intervals=[[int(r-j+1),int(r+1),int(cert.witness[r,j])] for r,j in zip(*np.nonzero(cert.witness))])
        return answer

    def search(self,history,**kwargs):
        return self.choose(self.prepare(history),**kwargs)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("path",nargs="?",default=str(Path(__file__).with_name("example.json")))
    p.add_argument("--model",choices=("lexical","fusion"),default="lexical")
    p.add_argument("--device",choices=("auto","cpu","cuda"),default="auto")
    p.add_argument("--rule",choices=("joint","robust","item","maximin"),default="joint")
    p.add_argument("--max-nodes",type=int,default=500)
    p.add_argument("--witness",action="store_true",help="include the actual worst coupling and rival")
    args = p.parse_args()
    record = json.loads(sys.stdin.buffer.read() if args.path=="-" else Path(args.path).read_bytes())
    if "documents" not in record and record.get("corpus")!="multidoc2dial":
        raise ValueError("provide documents or explicitly select the locally cached multidoc2dial corpus")
    with redirect_stdout(sys.stderr):
        engine = Retriever(record.get("documents"),args.model,args.device)
        answer = engine.search(record["history"],mode=args.rule,max_items=record.get("max_items",10),
            max_words=record.get("max_words"),max_nodes=args.max_nodes,show_witness=args.witness)
    print(json.dumps(answer,indent=2,ensure_ascii=False))


if __name__=="__main__":
    main()
