"""Certificate for the decaying (3,4) and (4,4) jets.
Only the optional sparse elimination accelerator is imported from the supplied q7 folder.
Pass its directory as argv[1] if needed. Use -B to disable pyc output.
"""
from itertools import combinations_with_replacement as cwr,product
from collections import Counter
import math
P=65521
def setup(b):
 d=[None,None,0,1,4][b]
 alpha=[None,None,2,3,4][b]
 cx=8+alpha;cy=2*b-1
 deg=d+8*b
 low=[
   [0,0,0,0,0],
   [0,-2,-2,-2,-2],
   [0,-2,-2,-2,-2],
   [2,-1,-1,-1,-1],
   [4,2,2,2,2],
 ]
 def words():
  Y=list(cwr(range(cy+1),4))
  for x in cwr(range(cx+1),b):
   for y in Y:
    if sum(y)+sum(x)!=deg:continue
    if any(sum(x[:i])+sum(y[:j])<(t:=2*i*j+low[i][j]) or i*cx+j*cy-sum(x[b-i:])-sum(y[4-j:])<t
            for i in range(1,b+1)for j in range(5) if i+j<b+4):continue
    yield x,y
 return b,d,cx,cy,deg,low,list(words())
class Piv:
 def __init__(self,n):
  self.n=n;self.p={}
 def dim(self):return self.n-len(self.p)
 def add(self,c):
  p=self.p
  while c:
   i=min(c);v=c[i]
   if i in p:
    for j,u in p[i].items():
     a=(c.get(j,0)-v*u)%P
     if a:c[j]=a
     else:c.pop(j,None)
   else:
    w=pow(v,-1,P);p[i]={j:u*w%P for j,u in c.items()};break
 def length(self):
  return sum(map(len,self.p.values()))
 def null(self):
  import numpy as np
  ns=np.zeros((self.n,self.dim()),np.int64)
  count=0
  for i in reversed(range(self.n)):
   if i not in self.p:
    ns[i,count]=1;count+=1
   else:
    for j,v in self.p[i].items():
     if j>i:ns[i]-=v*ns[j]
    ns[i]%=P
  return ns
def deriv(W):
 out={}
 for j,(x,y) in enumerate(W):
  for n,z in enumerate((x,y)):
   for a,t in enumerate(z):
    if not t or (a and z[a-1]==t):continue
    v=z[:a]+(t-1,)+z[a+1:]
    w=(v,y) if n==0 else (x,v)
    out.setdefault(w,{})[j]=t*v.count(t-1)
 return out

from packets import targets,coefficient,allwords
from functools import cache
from itertools import permutations,combinations
from math import prod,comb
import numpy as np
s=[0,0,1,3,8,16,26,39,54,71,91]
def det(a):
 # small matrix
 a=[list(row)for row in a]
 m=1
 for r in range(len(a)):
  for k in range(r,len(a)):
   if a[k][r]%P:break
  else:return 0
  if r!=k:a[k],a[r]=a[r],a[k];m=-m
  x=a[r][r]%P;m=m*x%P
  d=pow(x,-1,P)
  for k in range(r+1,len(a)):
   u=d*a[k][r]%P
   for j in range(r+1,len(a)):
    a[k][j]=(a[k][j]-u*a[r][j])%P
 return m
def van(x):return prod(b-a for a,b in combinations(x,2))%P
def evaluate(label,x,y):
 A=[[(comb(e,h)*pow(a,e-h,P))%P for e in label]for a in x for h in (0,)]
 A.extend([[(comb(e,h)*pow(a,e-h,P))%P for e in label]for a in y[1:]for h in (0,1,2)])
 # y[0]=0, stripped coefficient 0,1,2
 return det(A)
@cache
def basis(k,e=0):
 lab=[u for u in targets(k-3,s[k]+e-3,3)if all(sum(u[:j])+3>=s[j+3]for j in range(k-2))]
 names=[u for q,u in allwords(k,s[k]+e)]
 return lab,np.array([[coefficient((0,1,2)+a,v) for v in names]for a in lab],np.int64)
@cache
def perms(c):
 return tuple(sorted(set(permutations(c))))
def mono(c,x):return sum(prod(pow(z,e,P)for e,z in zip(lab,x))for lab in perms(c))%P
def evals(k,x,y,e=0):
 lab,Y=basis(k,e)
 base=(van(x)*pow(van(y),21,P)*prod(pow(z-w,5,P)for z in x for w in y))%P
 V=np.array([evaluate(a,x,y)for a in lab],np.int64)
 return V@Y%P*pow(base,-1,P)*(-1)**(len(x)*(len(y)+1))%P
@cache
def loc(i,j,d,list_xy,n):
 import random
 g=random.Random(33+i*27+j)
 data=[];M=[]
 for h in range(n):
  xx=tuple(g.sample(range(1,P),i+j-1))
  x=xx[:i];y=(0,)+xx[i:]
  M.append(evals(i+3*j,x,y))
  data.append([mono(u,x)*mono(v,y)%P for u,v in list_xy])
 return np.array(data,np.int64),np.array(M,np.int64)
def eliminate(A,Y):
 A=A.copy();Y=Y.copy()
 t=0
 for j in range(Y.shape[1]):
  rr=np.flatnonzero(Y[t:,j])
  if not len(rr):continue
  k=t+rr[0]
  A[[t,k]]=A[[k,t]];Y[[t,k]]=Y[[k,t]]
  mult=Y[t+1:,j,None]*pow(int(Y[t,j]),-1,P)%P
  A[t+1:]=(A[t+1:]-mult*A[t])%P
  Y[t+1:]=(Y[t+1:]-mult*Y[t])%P
  t+=1
 return A[t:]
def cond(W,cx,cy,i,j,inv,extra=0):
 # map to coefficients of leading restriction; translation allows y_1=0
 d=s[i+3*j]+extra-comb(i+3*j,2)-12*comb(j,2)-2*i*j
 out={};lst=set()
 for u,(x,y)in enumerate(W):
  if inv:x=tuple(cx-v for v in x[::-1]);y=tuple(cy-v for v in y[::-1])
  for ix in set(combinations(x,i)):
   for iy in set(combinations(y,j)):
    if iy[0] or sum(ix)+sum(iy)!=d:continue
    r=tuple(sorted((Counter(x)-Counter(ix)).elements())),tuple(sorted((Counter(y)-Counter(iy)).elements()))
    out.setdefault(r,{})[(ix,iy)]=u
    lst.add((ix,iy))
 L=tuple(sorted(lst))
 if not L:return
 V,M=loc(i,j,d,L,min(55,len(L)+4))
 U=eliminate(V,M)
 assert M.shape[1]==len(V)-len(U)==3
 for rem,a in out.items():
  ix=[(u,a[w])for u,w in enumerate(L)if w in a]
  for row in U:
   c={z:int(row[q])for q,z in ix if row[q]}
   if c:yield c

from pathlib import Path
import sys,time
src=Path(__file__).resolve().parent/'_qa_q7'
if len(sys.argv)>1:src=Path(sys.argv[1])
if (src/'verify.py').exists() and (src/('exact.dll' if sys.platform=='win32' else 'exact.so')).exists():
 sys.path.insert(0,str(src))
 import verify as ref
else:ref=None
def modkernel(n,rows):
 if ref is None:
  pv=Piv(n)
  for row in rows:pv.add(row.copy())
  return pv.null()
 ref.lib.setup(n);cc=[];vv=[];nn=[0]
 for a in rows:
  for j,v in a.items():
   if v:cc.append(n-1-j);vv.append(int(v)%P)
  nn.append(len(cc))
 t=time.time()
 rank=ref.lib.ranker(len(nn)-1,*[np.array(a,dtype=np.int32)for a in (nn,cc,vv)])
 m=n-rank
 print('sparse',n,'x',len(nn)-1,'dim',m,'nnz',ref.lib.stats(),'sec',round(time.time()-t,3),flush=True)
 Z=np.zeros((n,m),np.int32)
 if m:ref.lib.solve(m,Z)
 ref.lib.setup(0)
 return Z[::-1].astype(np.int64)

from e4 import samples, evaluate as evaluate_DP
from collections import defaultdict

def ker(U):
 a=Piv(U.shape[1])
 for r in U:
  a.add({j:int(x)for j,x in enumerate(r)if x})
 return a.null()

def joint(b,W,V,bound=4):
 data={W[i]:V[i]for i in range(len(W))}
 store=[]
 for alpha in [b,b-1]:
  t=8+alpha
  W1=[];U=[]
  for (x,y),v in data.items():
   if t not in x:continue
   a=list(x);a.remove(t);W1.append((tuple(a)+(t,),y));U.append(v)
  if alpha==b-1:
   upper=defaultdict(lambda:np.zeros(V.shape[1],np.int64))
   for (x,y),v in data.items():
    if max(x)!=t+1:continue
    x=x[:-1]
    for z in set(x):
     a=list(x);a.remove(z);a.append(z+1);a=tuple(sorted(a))
     upper[a+(t,),y]-=v*a.count(z+1)
    for z in set(y):
     a=list(y);a.remove(z);a.append(z+1);a=tuple(sorted(a))
     upper[x+(t,),a]-=5*v*a.count(z+1)
   upper.update({key:upper[key]+v for key,v in zip(W1,U)})
   W1=list(upper);U=list(upper.values())
  U=np.array(U,np.int64)%P
  store.append(np.vstack(list(samples(b,alpha,W1,U,bound,True))))
 R=V.shape[1];Y=[]
 for i,C in enumerate(store):
  Z=np.zeros((C.shape[0],R+sum(T.shape[1]-R for T in store)),np.int64)
  Z[:,:R]=C[:,:R]
  start=R+sum(T.shape[1]-R for T in store[:i])
  Z[:,start:start+C.shape[1]-R]=C[:,R:]
  Y.append(Z)
 M=np.vstack(Y);L=ker(M)
 print('joint',b,M.shape,L.shape,'null',L.shape[1],flush=True)
 return V@L[:R]%P


def checks():
 for i in (1,2):
  k=i+6;lab=[tuple(a)for u,a in allwords(k,s[k])]
  x=(2,5)[:i]; y=(0,11)
  full=evals(k,x,y)
  for col,w in enumerate(lab):
   val=sum(pow(y[1],z,P)*evaluate_DP(w,x,(2*i-z,))for z in range(2*i+3))
   assert val%P==full[col],(k,col,val%P,full[col])
  print("direct Slater check k",k,"pass",flush=True)
 for b in (3,4):
  b,d,cx,cy,deg,low,W=setup(b)
  cuts=[]
  if b==4:cuts=list(cond(W,cx,cy,2,2,False))
  rows=sorted(deriv(W).values(),key=len)+cuts
  print('b',b,'cut rows',len(cuts),flush=True)
  V=modkernel(len(W),rows)
  assert V.shape==({3:(1988,8),4:(19827,24)}[b])
  for r in rows:assert not (sum((x*V[j]for j,x in r.items()),np.zeros(V.shape[1],np.int64))%P).any()
  assert ker(V).shape[1]==0
  assert joint(b,W,V,5).shape[1]==0
if __name__=='__main__':
 assert __debug__
 checks()
