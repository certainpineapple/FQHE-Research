"""Symbolic-p determinants of rational wavefunction evaluations.
Run from the branch with source on sys.path. Integer p>=3 only.
"""
import os,sys
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'source'))
import flint as f
from flint import fmpz_poly as Z, fmpq_poly as Q, fmpq as F, nmod_mat
from itertools import combinations,permutations,product
from math import comb,factorial,prod,lcm,gcd
from functools import cache
from common import labels, sign, fall, delta, index
from jets import split,acval
from time import perf_counter
import random
p=Q([0,1])
pr=65521
def qsum(L):return sum(L,Q(0))
@cache
def left_right(k,e):
 seqs=labels(k,e)
 idx=index(k,e)
 B=[]
 for j,S in enumerate(seqs):
  seq=[]
  for rr in product(*(range(r+1)for d,r in S)):
   a=prod(comb(r,s)*fall(d+r,r-s)for (d,r),s in zip(S,rr))
   h=tuple((d,s) for (d,r),s in zip(S,rr))
   if a and len(set(h))==k:seq.append((idx[tuple(sorted(h))],a*sign(h)))
  B.append(seq)
 return B
class Value:
 def __init__(self,X,external=()):
  self.X=tuple(map(F,X))
  self.k=k=len(X)
  self.discr=prod(y-x for x,y in combinations(self.X,2))
  assert self.discr
  self.R={(0,)*k:Q([self.discr])}
  self.D={}
  self.V={}
  self.log={}
  for i,x in enumerate(self.X):
   for a in (1,2):
    self.log[i,0,a,0]=(-1)**(a-1)*(sum((x-z)**(-a)for j,z in enumerate(self.X)if i!=j)+sum(r*(x-z)**(-a) for z,r in external))
    for j,z in enumerate(self.X):
     if i==j:continue
     for b in (1,2):
      self.log[i,j,a,b]=(-1)**(a-1)*factorial(a+b-1)*(x-z)**(-a-b)
 def der(self,r):
  if r in self.R:return self.R[r]
  i=next(j for j,v in enumerate(r)if v)
  u=Q(0)
  for a in range(1,r[i]+1):
   d=list(r);d[i]-=a
   u+=self.der(tuple(d))*self.log[i,0,a,0]
   for j in range(self.k):
    if j==i:continue
    for b in range(1,r[j]+1):
     d[j]-=b
     u+=self.der(tuple(d))*(self.log[i,j,a,b]*comb(r[j],b))
     d[j]+=b
  self.R[r]=p*u
  return self.R[r]
 def left(self,seq):
  if seq in self.D:return self.D[seq]
  k=self.k;X=self.X
  def det(inds,rows):
   if not inds:return 1
   if len(inds)==1:return X[inds[0]]**rows[0]
   return sum((-1)**j*X[inds[0]]**power*det(inds[1:],rows[:j]+rows[j+1:])for j,power in enumerate(rows))
  A=tuple(tuple(d+r for d,t in seq if t==r) for r in range(3))
  sgn=sign(tuple(i for r in range(3)for i,(d,t)in enumerate(seq)if t==r))
  u=Q(0)
  for I in combinations(range(k),len(A[0])):
   rem=tuple(a for a in range(k)if a not in I)
   for J in combinations(rem,len(A[1])):
    K=tuple(a for a in rem if a not in J)
    r=tuple(0 if i in I else 1 if i in J else 2 for i in range(k))
    fac=sgn*sign(I+J+K)*prod(det(L,H) for L,H in zip((I,J,K),A))
    if fac:u+=self.der(r)*fac
  self.D[seq]=u
  return u
 def right(self,S):
  if S in self.V:return self.V[S]
  v=Q(0)
  for rr in product(*(range(r+1)for d,r in S)):
   a=prod(comb(r,s)*fall(d+r,r-s)for (d,r),s in zip(S,rr))
   h=tuple((d,s)for (d,r),s in zip(S,rr))
   if a and len(set(h))==self.k:v+=a*sign(h)*self.left(tuple(sorted(h)))
  self.V[S]=v
  return v
 def values(self,e):
  V=[self.left(s) for s in labels(self.k,e)]
  return [qsum(c*V[i]for i,c in row)for row in left_right(self.k,e)]
def value_AC(k,e,op,points):
 r=op.count('c');a=op.count('p')
 U=tuple(points[:r]);W=tuple(points[r:r+a]);X=points[r+a:]
 assert k==3*r+2*a+len(X)
 V=Value(X,[(F(u),3)for u in U]+[(F(w),2)for w in W])
 return [qsum(sg*prod(acval(L,p,y)for L,y in zip(u+w,U+W))*V.right(x) for sg,u,w,_,x in split(S,r,a,0))for S in labels(k,e)]
def value_W0(k,e,X):
 # W at zero. Taylor shifts on the three differentiated multipliers.
 import certify as ce
 V=Value(X,[(F(0),3)])
 def shifted(R):
  v=Q(0)
  for j in range(len(R)):
   A=tuple((d-int(i==j),a)for i,(d,a)in enumerate(R))
   if len(set(A))==len(A):v+=sign(A)*V.right(tuple(sorted(A)))
  return -p*v
 res=[]
 for S in labels(k,e):
  v=Q(0)
  from jets import lap
  for sg,L,R in lap(S,3):
   b=-3-sum(d for d,r in L)
   if b not in (0,1):continue
   w=Q(0)
   for j in (range(3)if b else [-1]):
    A=tuple((d+int(j==i),r) for i,(d,r)in enumerate(L))
    if len(set(A))==3:w+=Q(ce.w[index(3,1)[tuple(sorted(A))]])*sign(A)
   if w:v+=sg*w*(shifted(R) if b else V.right(R))
  res.append(v)
 return res
def star(X):
 out=[Q(0)for _ in labels(6,1)]
 for i,x in enumerate(X):
  dif=[y-x for y in X if y!=x]
  V=Value([F(1,d) for d in dif]+[F(0)])
  h=prod(dif)**5
  for j,w in enumerate(V.values(1)):out[j]+=h*w
 return out
def clear(V):
 den=lcm(*(int(v.denom()) for v in V))
 X=[v.numer()*(den//int(v.denom())) for v in V]
 g=gcd(*(int(v.content())for v in X))
 return [v//g for v in X] if g>1 else X
def select(R,val=4):
 if not R:return [],[]
 A=nmod_mat([[int(v(val))%pr for v in row] for row in R],pr)
 def piv(X):
  V,r=X.rref()
  return [next(j for j,c in enumerate(row)if c)for row in V.tolist()[:r]]
 return piv(A.transpose()),piv(A)
def det_poly(A):
 if len(A)<26:return bareiss(A)
 from detcheck import interpolate
 g=interpolate(A)
 if os.environ.get('JAIN_COMPARE_DET')=='1':
  assert g==bareiss(A)
  print('Bareiss and interpolation agree coefficient by coefficient.',flush=True)
 return g
def bareiss(A):
 # fraction-free Gaussian elimination
 X=[row[:]for row in A]
 n=len(X)
 prev=Z(1);sg=1
 for i in range(n-1):
  s=next((i1 for i1 in range(i,n) if X[i1][i]),None)
  if s is None:return Z(0)
  if s!=i:X[s],X[i]=X[i],X[s];sg=-sg
  v=X[i][i]
  for j in range(i+1,n):
   w=X[j][i]
   for k in range(i+1,n):
    t=v*X[j][k]-w*X[i][k]
    if i:
     t,z=divmod(t,prev)
     assert not z
    X[j][k]=t
  prev=v
 return sg*X[-1][-1]
def checkpoly(g):
 assert g
 if g.degree()<=0:return
 z=g(Z([3,1]))
 if z[0] and (all(v>=0 for v in z.coeffs()) or all(v<=0 for v in z.coeffs())):
  print('  no root >=3: uniform coefficient sign after translation; deg',g.degree(),flush=True)
  return
 rt=[int(r)for r,m in g.roots()if r>=3]
 assert not rt,rt
 print('  integer roots >=3:',rt,'; deg',g.degree(),flush=True)
def certify(name,rows,rk,verbose=False):
 tm=perf_counter()
 R=[]
 for i,row in enumerate(rows):
  R.append(clear(row))
  if len(R)<rk:continue
  I,J=select(R)
  if len(I)==rk:break
 assert len(I)==rk,(name,len(I),rk)
 if name==(6,3,('p','w')):
  assert J==list(range(49))
  print('Six-particle allowed basis: first 49 sorted right-ordered labels.',flush=True)
 V=[[R[i][j]for j in J]for i in I]
 g=det_poly(V)
 checkpoly(g)
 print(name,'rank >=',rk,'rows',len(R),'det degree',g.degree(),'seconds',round(perf_counter()-tm,1),flush=True)
 if verbose:print('I',I,'J',J)
 return g
def points(k,n=100,seed=81311):
 rng=random.Random(seed)
 for _ in range(n):yield tuple(rng.sample(range(1,20),k))
def probe(k,e,ops,dim,q=0):
 def rows():
  for op in ops:
   n=k-2*op.count('c')-op.count('p')-(3 if op=='w' else 0)
   for xs in points(n,dim+3):
    yield value_AC(k,e,op,xs)if op!='w' else value_W0(k,e,xs)
 return certify((k,e,ops),rows(),dim)
def verify_local():
 tests=[(4,0,('p',),3),(4,1,('p','w'),6),
  (5,0,('pp','c'),3),(5,1,('p',),10),(5,2,('p','w'),21),
  (6,0,('pc',),1),(6,1,('pp','c'),9),(6,2,('p',),21),(6,3,('p','w'),49),
  (7,0,('ppp','cc','p'),3)]
 for x in tests:probe(*x)
def verify_star():
 def rows():
  for X in points(6,60,1620):
   v=Value(X)
   yield v.values(2)+star(X)
 certify('D6[2] + star',rows(),27)
if __name__=='__main__':
 assert __debug__
 if 'local' in sys.argv or len(sys.argv)==1:verify_local()
 if 'star' in sys.argv or len(sys.argv)==1:verify_star()
