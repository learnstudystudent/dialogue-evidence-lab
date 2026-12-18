"""Extended version of next/decision/retrieve.Context with two E5 channels."""
from __future__ import annotations

import numpy as np

from fusion_data import md

rank,BASE,clip=md.rank,md.BASE,md.clip


class Context(md.Context):
    def supply_semantic_queries(self,current,history):
        if current.shape!=(self.index.n,) or history.shape!=(self.index.n,):
            raise ValueError("Expected E5 scores over the complete document universe")
        self.ea,self.eb=current,history

    def predict(self,a,qlen):
        index = self.index
        scores = dict(A=a,B=self.b,R=self.r,H=self.h,EA=self.ea,EB=self.eb)
        tops = {k:rank(s) for k,s in scores.items()}
        baseline = {name:index.expand(tops[k],steps) for name,(k,steps) in BASE.items()}
        limit = sum(int(index.words[x]) for x in baseline["F"])
        selections = [row for row in baseline.values()] + [
            clip(row,index.words,limit) for row in baseline.values()]
        sparse = {x for k,n in (("A",5),("B",10),("R",5),("H",3)) for x in tops[k][:n]}
        sparse_pool = {x for c in sparse for x in index.offset(c,range(-2,7))}
        anchors = sparse | set(tops["EA"][:4]) | set(tops["EB"][:4])
        pool = {x for c in anchors for x in index.offset(c,range(-2,7))}
        ids = np.asarray(sorted(pool,key=lambda i:index.order[i]),dtype=np.int32)
        # Number of valid consecutive items ending at each candidate, clipped at 3.
        order,doc,pos = index.order[ids],index.doc[ids],index.pos[ids]
        adj = (np.diff(order)==1) & (np.diff(doc)==0)
        prev = np.r_[False,adj]
        run = 1+prev.astype(np.int32)+(prev & np.r_[False,prev[:-1]])
        end = np.repeat(np.arange(len(ids),dtype=np.int32),run)
        width = np.arange(1,len(end)+1,dtype=np.int32)-np.repeat(run.cumsum()-run,run)
        start = end-width+1
        assert np.all((width>=1)&(width<=3)) and np.all(doc[start]==doc[end])
        left,right = ids[start],ids[end]
        p,q = pos[start],pos[end]
        size = index.sizes[doc[end]]
        leftpos,rightpos = order[start],order[end]
        # The only position features are relative to the document, selected group or peak.
        wc = index.words[ids]
        def total(v):
            cs = np.r_[0,np.cumsum(v)]
            return cs[end+1]-cs[start]
        features = [width,p,size-1-q,p/size,size,wc[start],wc[end],total(wc),
                    np.full(len(width),self.round),np.full(len(width),qlen),np.full(len(width),self.rlen)]
        nd = len(ids)
        neighbors = []
        for side,d in ((leftpos,-2),(leftpos,-1),(rightpos,1),(rightpos,2)):
            jj = index.ordered[(side+d).clip(0,index.n-1)]
            ok = ((p+d>=0) if d<0 else (q+d<size))
            neighbors.append((jj,ok))
        doc_top = np.unique(doc)
        for k,s in scores.items():
            top = tops[k]
            global_peak = s[top[0]]
            denom = max(1e-9, global_peak)
            v = s[ids]
            # Full-document maxima. Stable first peak in physical order.
            peaks = {}
            for d in doc_top:
                local = s[index.docs[d]]
                j = int(np.argmax(local))
                peaks[d] = (local[j],j)
            peak,peakpos = np.asarray([peaks[d] for d in doc]).T
            best = np.maximum(np.maximum(v[start],v[end]),v[(start+end)//2])
            ranks = {x:i for i,x in enumerate(top,1)}
            rv = np.array([ranks.get(int(i),21) for i in ids])
            near = np.minimum(np.minimum(rv[start],rv[end]),rv[(start+end)//2])
            features.extend([v[start],v[end],best,total(v)/width,best/denom,near,peak[end],
                             peak[end]/denom,p-peakpos[end],q-peakpos[end],peak[end]-best,
                             np.full(len(width),global_peak-s[top[1]]),
                             np.full(len(width),global_peak)])
            for jj,ok in neighbors:
                features.append(np.where(ok,s[jj]/denom,-1))
        x = np.column_stack(features).astype(np.float32)
        assert np.isfinite(x).all() and nd <= 279 and x.shape[1]==113
        row=np.stack((start,end),axis=1).astype(np.int16)
        both=dict(x=x,ids=ids,run=run,cap=limit,selected=selections,rows=row)
        # A group exists in the original pool iff all its individual positions do.
        keep=np.array([int(i) in sparse_pool for i in ids],dtype=bool)
        assert int(keep.sum())==len(sparse_pool) and sparse_pool <= pool
        retained=total(keep.astype(np.int32))==width
        compact=np.cumsum(keep)-1
        original_rows=compact[row[retained]].astype(np.int16)
        original_run=np.bincount(original_rows[:,1],minlength=len(sparse_pool)).astype(np.int32)
        assert np.all((1<=original_run)&(original_run<=3)) and len(original_run)<=207
        original=dict(x=x[retained],ids=ids[keep],run=original_run,cap=limit,
                      selected=selections,rows=original_rows)
        assert np.array_equal(original["ids"][original_rows],ids[row[retained]])
        self.semantic_top=np.array([tops["EA"],tops["EB"]])
        return original,both
