from cert9 import *
from functools import cache
from pathlib import Path
P=65521
@cache
def parts(d,m=9):
 if d==0:return [()]
 if d<2:return []
 return [(i,)+b for i in range(2,min(d,m)+1) for b in parts(d-i,i)]
def values(d,z):
 z=(z-z.sum(1)[:,None]*pow(9,-1,P))%P
 e=[np.ones(len(z),np.int64)]+[np.zeros(len(z),np.int64) for _ in range(9)]
 for x in z.T:
  for j in range(9,0,-1):e[j]=(e[j]+x*e[j-1])%P
 A=np.ones((len(parts(d)),len(z)),np.int64)
 for j in range(2,10):
  ns=np.array([x.count(j) for x in parts(d)])
  b=[e[0]]
  for l in range(ns.max()):b.append(b[-1]*e[j]%P)
  A=A*np.array(b)[ns]%P
 return A.T
def seed(d):
 rng=np.random.default_rng(d)
 n=len(parts(d))
 z=rng.integers(P,size=(n+20,9));z[:,:3]=0
 M=[values(d,z)]
 w=pow(17,(P-1)//48,P);assert len({pow(w,i,P) for i in range(48)})==48
 for k,h in [(7,19),(8,29)]:
  z=rng.integers(P,size=(28,1,9))*np.ones((1,48,1),np.int64)
  z[:,:,:k]=z[:,:,:k]*np.array([pow(w,i,P) for i in range(48)])[None,:,None]%P
  V=values(d,z.reshape(-1,9)).reshape(-1,48,n)
  B=np.array([[pow(w,-i*j,P) for j in range(48)] for i in range(h)],float)
  M.append((B@V.astype(float)).astype(np.int64).reshape(-1,n)%P)
 A=np.vstack(M)
 print('seed',d,A.shape,flush=True)
 H,l=mod(A).nullspace()
 print('null',l,flush=True)
 assert l=={39:6,40:12}[d]
 X=np.array([int(H[i,j]) for i in range(n) for j in range(l)],np.int64).reshape(n,l)
 assert not np.any(A@X%P)
 np.save(f'base{d}',X)
if __name__=='__main__':
 for d in [39,40]:seed(d)
