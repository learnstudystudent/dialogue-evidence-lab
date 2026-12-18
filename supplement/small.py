import numpy as np, itertools as it, sys
from scipy.optimize import linprog
from random import Random
from functools import lru_cache
def lp(matrix):
 m,n=matrix.shape
 r=linprog([0]*n+[1],A_ub=np.column_stack((matrix,-np.ones(m))),b_ub=np.zeros(m),
           A_eq=[[1]*n+[0]],b_eq=[1],bounds=(0,None),method='highs')
 if not r.success: raise ValueError
 return r.fun,r.x[:-1]
@lru_cache(64)
def configurations(n):
 return np.array(list(it.product([0,1],repeat=n)))
def examine(lo,hi,h,w,k,B,verbose=False):
 n=len(w)
 z=configurations(n)
 z=z[(z @w<=B)&(z.sum(1)<=k)]
 m=np.all(z[None,:,:]>=z[:,None,:],axis=2).sum(axis=1)==1
 z=z[m]
 if len(z)<=1:return
 g=sorted({tuple(sorted(zip(lo,p))) for p in set(it.permutations(hi))
              if all(0<=r-l<h for l,r in zip(lo,p))})
 if len(g)<=1:return
 def mk(a,b):
  return np.min(z[:,a:b+1],axis=1)
 d={p:mk(*p) for t in g for p in t}
 mat=np.array([sum(d[p] for p in t) for t in g])
 V,j=np.unique(mat,axis=1,return_index=True)
 z=z[j]
 dom = np.all(V[:,None,:]>=V[:,:,None],axis=0).sum(axis=1)==1
 z=z[dom];V=V[:,dom]
 if len(z)<=1:return
 D=V[:,:,None]-V[:,None,:]
 if not any(not (q==q.max(axis=0)).all(axis=1).any() for q in D.transpose((1,0,2))):return
 R=V.max(axis=1,keepdims=True)-V
 A=D.max(axis=0)
 if not A.max(axis=0).min():return
 v,p=lp(R)
 if (A@p).max()<v+1e-6:return
 u,m=lp(A)
 if v+1e-5<u:
  print('FOUND',lo,hi,w,k,B,h,'real',v,p,'fake',u,m,'simplified',len(g),len(z),sep='\n',flush=True);return True
rng=Random(636)
h=int(sys.argv[1]); n=int(sys.argv[2]);count=0;sample=int(sys.argv[3])
visited=set()
cells=[(a,b) for a in range(n) for b in range(a,min(n,a+h))]
for r in range(0,5):
 for t in range(5000):
  start=[0,1,3]
  end=[1,3,4]
  for i in range(r):
   x,y=rng.choice(cells)
   start.append(x);end.append(y)
  if sample==0:
   w=[1]*n; k=rng.randint(2,min(n-1,4));B=k
  else:
   B=rng.randint(3,6)
   w=[rng.randint(1,max(2,B)) for _ in range(n)]
   k=rng.randint(2,min(n-1,4))
  key=(tuple(sorted(start)),tuple(sorted(end)),tuple(w),k,B)
  if key in visited: continue
  visited.add(key)
  if examine(start,end,h,w,k,B):
   print(n,h,r,t,flush=True);raise SystemExit
  if r==0 and t>=400:break
 print('failed',n,h,r,flush=True)
