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
  print('FOUND',lo,hi,w,k,B,h,'real',v,p,'fake',u,m,'ind',g, z,V,A,sep='\n',flush=True);return True
rng=Random(61342)
for h in [int(sys.argv[1])]:
 for t in range(100000):
  n=rng.randint(5,9)
  start=[0,1,3]
  end=[1,3,4]
  for i in range(rng.randint(0,3)):
   x=rng.randrange(n)
   start.append(x)
   end.append(rng.randint(x,min(n-1,x+h-1)))
  B=rng.randint(3,10)
  w=[rng.randint(1,max(2,B-2)) for _ in range(n)]
  if t%2==0:w[1]=w[3]=B//3
  k=rng.randint(2,min(n,4))
  if examine(start,end,h,w,k,B):
   print(t,flush=True);break
  if t%5000==0: print('t',t,flush=True)
