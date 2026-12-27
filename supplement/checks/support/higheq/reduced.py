"""Exact elementary linear algebra for the local Jain 3/7 certificate.
The determinant recurrence in exact10.cpp is supplied by Jain37_q7.
All assertions must be enabled. Paths are relative to this file.
"""
import math, json, os
from collections import defaultdict
from functools import lru_cache
from time import perf_counter as now
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"lib"))
from flint import nmod_mat,fmpz_mat,fmpq_mat,fmpq
from math import gcd,isqrt,lcm
from itertools import count, combinations
from itertools import accumulate
from pathlib import Path
from math import comb, factorial
import ctypes as ct
import sys
import numpy as np

if not __debug__:
    raise RuntimeError('Run with Python assertions enabled.')
here = Path(__file__).resolve().parent
lib = ct.CDLL(str(here / ('exact10.dll' if sys.platform == 'win32' else 'exact10.so')))
I = np.ctypeslib.ndpointer(np.int32, flags='C_CONTIGUOUS')
O = np.ctypeslib.ndpointer(np.uint32, flags='C_CONTIGUOUS')
lib.ranker.argtypes = [ct.c_int, I, I, I]
lib.solve.argtypes = [ct.c_int, I]
lib.coefficients.argtypes = [ct.c_int] * 3 + [I, I, O]
lib.solve.restype = lib.coefficients.restype = None
P = 65521
assert all(P % i for i in range(2, 257))

S=[0,0,1,3,8,16,26,39,54,71,91]
A=[0]*4+[8,17,28,41,57,75,95]
def basis(n,t,C=None,order=S):
 F=t-order[n-1] if C is None else C
 b=[max(order[i],t-(n-i)*F+order[n-i]) for i in range(1,n)]+[t]
 def go(x,r,q):
  i=n-len(q)
  if i==0:
   if r==0:yield q
   return
  a=max(x,r-(i-1)*F+comb(i-1,2),b[n-i]-t+r)
  z=min(F-i+1,(r-comb(i,2))//i)
  for j in range(a,z+1):yield from go(j+1,r-j,q+(j,))
 return list(go(0,t,()))
@lru_cache(None)
def ops(n,t):
 d=t-n*(n-1); r=[(i,j)for i in range(-2,d+5)for j in range(3) if i+j>=0]
 def go(x,m,y):
  if m==0:
   if y==0:yield ()
   return
  for i in range(x,len(r)-m+1):
   if sum(h for h,j in r[i:i+m])>y:break
   for e in go(i+1,m-1,y-r[i][0]):yield (r[i],)+e
 return list(go(0,n,d))
def coef(n,t,B):
 seq=ops(n,t);assert n<=10
 out=np.empty((len(B),len(seq),4),np.uint32)
 lib.coefficients(n,len(B),len(seq),np.ascontiguousarray(B,np.int32),
          np.ascontiguousarray(seq,np.int32),out)
 y=out[:,:,3].view(np.int32).astype(object)
 for j in (2,1,0):y=y*(1<<32)+out[:,:,j].astype(object)
 return y
def rk(y):return nmod_mat((y%P).astype('int64').tolist(),P).rank() if y.size else 0
def null(y):
 if not y.size:return np.eye(y.shape[1],dtype='int64')
 Z,d=nmod_mat((y%P).astype('int64').tolist(),P).nullspace()
 return np.asarray([[int(Z[i,j])for j in range(d)]for i in range(Z.nrows())],dtype='int64')

def rrows(A):
 if not A.size:return []
 # data usually wide after transpose, RREF pivots
 z,d=nmod_mat((A.T%P).astype('int64').tolist(),P).rref()
 ii=[]; j=0
 for i in range(d):
  while not z[i,j]:j+=1
  ii.append(j);j+=1
 return ii

def mm(A,B):
 if not A.size or not B.size:return np.zeros((len(A),B.shape[1]),'int64')
 assert A.shape[1]*P**2<2**53
 assert int(A.max())<P and int(A.min())>-P and int(B.max())<P and int(B.min())>-P
 return (A.astype('float64')@B.astype('float64')).astype('int64')%P
def test(B,X,conditions,stages=False):
 if not B:return X
 idx={b:i for i,b in enumerate(B)}; n=len(B[0]);t=sum(B[0])
 Q=np.eye(X.shape[1],dtype=np.int64)
 for key,(G,L) in sorted(conditions.items()):
  k,l=key
  if k>=n or not Q.shape[1]:continue
  F=max(b[-1] for b in B)
  eq=[]
  for sp in specs(n-k,t-l,F):
   v=np.zeros((len(G),X.shape[1]),np.int64)
   for j,g in enumerate(G):
    i=idx.get(tuple(sorted(g+sp)))
    if i is not None:v[j]=X[i]*(-1)**sum(x>y for x in g for y in sp)
   if np.any(v):eq.append(mm(L,v))
  if not eq:continue
  M=mm(np.vstack(eq),Q);d=Q.shape[1]
  if not np.any(M):continue
  Q=mm(Q,null(M))
  if stages and Q.shape[1]!=d:print('    ',key,'rank consumed',d-Q.shape[1],'rem',Q.shape[1],flush=True)
 return mm(X,Q)
def specs(n,t,F,lo=0):
 if n==0:
  if t==0:yield ()
  return
 for i in range(max(lo,t-(n-1)*F+comb(n-1,2)),min(F-n+1,(t-comb(n,2))//n)+1):
  for a in specs(n-1,t-i,F,i+1):yield (i,)+a

lc=ct.CDLL(str(here/('upper.dll' if sys.platform=='win32' else 'upper.so')))
lc.reduce_mod.argtypes=[ct.c_int,ct.c_int,I,I,I,ct.c_int,I]
lc.solve_mod.argtypes=[ct.c_int,ct.c_int,I]
lc.solve_mod.restype=None
def equations(B):
 rows={}
 for j,a in enumerate(B):
  for i,v in enumerate(a):
   if v and (not i or a[i-1]+1<v):rows.setdefault(a[:i]+(v-1,)+a[i+1:],[]).append((j,v))
 R=sorted(rows.values(),key=lambda x:(x[-1][0],len(x)))
 ind=np.array([0]+list(accumulate(map(len,R))),dtype=np.int32)
 A=np.array([q for r in R for q in r],np.int32).reshape(-1,2)
 return ind,A[:,0].copy(),A[:,1].copy()
def hmod(B,eq,p):
 ind,col,val=eq;n=len(B)
 assert n*p**2<2**62
 free=np.empty(n,np.int32)
 d=lc.reduce_mod(n,len(ind)-1,ind,col,val,p,free)
 Y=np.zeros((n,d),np.int32)
 if d:lc.solve_mod(d,p,Y)
 return free[:d].copy(),Y
def check(B,eq,X,block=12):
 ind,col,val=eq
 for j in range(0,X.shape[1],block):
  a=val[:,None]*X[col,j:j+block]
  assert not np.any(np.add.reduceat(a,ind[:-1],axis=0)) if len(val) else True
def primes():
 for n in count(2**23-1,-2):
  if all(n%i for i in range(3,isqrt(n)+1,2)):yield n
def rr(x,m):
 a,b=m,x; u,v=0,1
 while b*b*2>=m:a,b,u,v=b,a%b,v,u-a//b*v
 if v*v*2>=m or gcd(v,b)!=1:return None
 return abs(v)

def exact_hw(B,show=False,maxrt=100):
 eq=equations(B);t0=now()

 M=1;R=None; vals=[];den=0
 for i,p in enumerate(primes()):
  if i>=maxrt:raise RuntimeError("more primes")
  free,Y=hmod(B,eq,p)
  if not len(free):return free,Y.astype(object)
  if not vals:
   free0=free
   rng=np.random.default_rng(31004)
   ix=rng.integers(0,Y.size,(6,min(10000,Y.size*2)))
   wt=rng.integers(-100,101,ix.shape)
   R=[0]*len(ix)
  if not np.array_equal(free,free0):print('!skipped',p);continue
  v=np.sum(Y.ravel()[ix]*wt,axis=1)%p
  M0=M;M*=p
  inv=pow(M0,-1,p)
  R=[a+M0*((int(b)-a)*inv%p)for a,b in zip(R,v)]
  vals.append((p,Y))
  d=[rr(u,M) for u in R]
  if show:print('      step',i+1,len(B),len(free),'bits',M.bit_length(),[a.bit_length()if a else 0 for a in d],round(now()-t0,2),flush=True)
  if None in d or not all(d):continue
  cur=lcm(*d)
  if cur.bit_length()*2>=M.bit_length():continue
  if cur!=den:den=cur;continue
  # exact CRT lift at estimated common denominator
  X=np.empty(Y.shape,object)
  u=[(M//p)*pow(M//p,-1,p)*den%M for p,_ in vals]
  for j in range(0,len(B),256):
   temp=sum(k*y[j:j+256].astype(object) for k,(_,y) in zip(u,vals))
   X[j:j+256]=(temp+M//2)%M-M//2
  for _ in range(100):
   a=int(max(abs(X.min()),abs(X.max())))
   if a*a*2<M:break
   step=rr(a,M)
   if not step or step==1 or step.bit_length()>M.bit_length()//4:break
   den*=step;X=(X*step+M//2)%M-M//2
  try:
   check(B,eq,X)
   assert np.array_equal(X[free],den*np.eye(len(free),dtype=object))
  except AssertionError:
   if show:print("reconstruction failure",flush=True)
   continue

  return free,X

def primitiverow(row):
 r=[int(v)for v in row];q=gcd(*r)
 if not q:return r
 if next(v for v in r if v)<0:q=-q
 return [v//q for v in r]
def kerint(A):
 if not A.size:return np.eye(A.shape[1],dtype=object)
 Z,d=fmpz_mat(A.tolist()).nullspace()
 if not d:return np.empty((A.shape[1],0),object)
 return np.array([primitiverow([Z[i,j] for i in range(Z.nrows())])for j in range(d)],object).T.copy()

samples={(v['k'],v['m']):v for v in json.loads((here/'samples.json').read_text('utf-8'))}
def subrows(B,X,G):
 I={b:i for i,b in enumerate(B)}
 Z=np.zeros((len(G),X.shape[1]),X.dtype)
 for j,b in enumerate(G):
  if b in I:Z[j]=X[I[b]]
 return Z

def modular(Q,scales):
 A=(Q%P).astype(np.int64)
 return A*np.array([pow(int(x),-1,P)for x in scales],np.int64)[:,None]%P

def row_record(n,t,v):
 G=[tuple(g)for g in v['G']]
 assert len(set(G))==len(G) and all(len(g)==n and sum(g)==t and min(g)>=0 and tuple(sorted(set(g)))==g for g in G)
 if t<S[n]:
  assert not ops(n,t) and v['rank']==0
  return G,np.eye(len(G),dtype=object),[1]*len(G)
 Y=coef(n,t,G)
 J=rrows(Y); r=len(J)
 assert r==v['rank']
 if len(G)==r:return G,np.zeros((0,r),dtype=object),[]
 # Exact left kernel. Check the identity rather than rely on a mod-p null vector.
 T=kerint(Y.T).T
 assert T.shape==(len(G)-r,len(G)) and not np.any(T@Y)
 E=[j for j in range(len(G))if j not in J]
 Q=[];scales=[]
 for j in E:
  h=np.flatnonzero(T[:,j])
  assert len(h)==1
  q=T[h[0]]
  if q[j]<0:q=-q
  assert sum(q[l]!=0 for l in E)==1
  Q.append(q);scales.append(int(q[j]))
 Q=np.asarray(Q,object)
 assert np.array_equal(modular(Q,scales),null(Y.T).T)
 return G,Q,scales

def exact_eq(n,t,F,B,X,data,new=False):
 idx={a:i for i,a in enumerate(B)}; R=[]
 if not X.size:return np.zeros((0,X.shape[1]),object)
 for k,l in sorted(data):
  if new and (k,l)!=(n,t):continue
  if not new and k>=n:continue
  G,Q,_=data[k,l]
  L=fmpz_mat(Q.tolist())
  for sp in specs(n-k,t-l,F):
   yi=[idx.get(tuple(sorted(g+sp)),-1)for g in G]
   if not yi or max(yi)<0:continue
   z=X[yi].copy();z[np.array(yi)<0]=0
   z*=np.array([(-1)**sum(x>y for x in g for y in sp)for g in G],object)[:,None]
   e=L*fmpz_mat(z.tolist())
   R.extend(primitiverow(a) for a in e.tolist() if any(a))
 return np.array(R,dtype=object).reshape(-1,X.shape[1])

def qrank(M):return fmpz_mat(M.tolist()).rank() if M.size else 0

