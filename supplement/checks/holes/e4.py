"""Top coefficient of four triple restrictions in B convention.
Row labels (displacement, differentiation order).  At bottom set one center zero.
Rescaling of Delta_x or overall phase within a column does not affect ranks.
"""
from functools import cache
from itertools import permutations, product, combinations, combinations_with_replacement
from math import comb, prod, factorial
from collections import defaultdict,Counter
from packets import P,coefficient,allwords,targets
import numpy as np
def sgn(u):
 return (-1)**(sum(a>b for a,b in combinations(u,2))%2)
def dist(k):return sum([-2,-1,-1]+[j//3-1 for j in range(3,k)])
def minimum(k):return k*(k-1)+dist(k)
def excess(w):return sum(i[0] for i in w)-dist(len(w))
S3=[(p,sgn(p))for p in permutations(range(3))]
@cache
def triples(R):
 out=0
 for a,m in S3:
  for b,n in S3:
   D=[x+y+d for x,y,(d,r)in zip(a,b,R)]
   out+=m*n*prod((1,v+1,(v+1)*(v+2))[r]for v,(d,r)in zip(D,R))*prod(y-x for x,y in combinations(D,2))//2
 return out%P
@cache
def partitions(n,lo=1):
 if n==0:return ((),)
 return tuple((x,)+p for x in range(lo,n+1)for p in partitions(n-x,x))
@cache
def coeff(p):
 return pow(-2,len(p),P)*pow(prod(x**n*factorial(n)for x,n in Counter(p).items()),-1,P)%P
@cache
def moves(w,p):
 if not p:return ((w,1),)
 z=defaultdict(int)
 for u,c in moves(w,p[:-1]):
  d=p[-1]
  for j,(v,r) in enumerate(u):
   a=(v+d,r)
   if a in u:continue
   b=u[:j]+(a,)+u[j+1:]
   z[tuple(sorted(b))]+=c*sgn(b)
 return tuple((k,v%P)for k,v in z.items()if v%P)
@cache
def triple(R,p):
 if sum(r for d,r in R)<3:return 0
 return sum(v*triples(u)for u,v in moves(R,tuple(-i for i in p)))%P
@cache
def reduce3(w,j):
 # right block of three at infinity; denominator expansion later
 k=len(w);L=k-3;out=defaultdict(int)
 for ix in combinations(range(k-1,-1,-1),3):
  t=sum(w[i][0]for i in ix)+3-L+j
  if t<0:continue
  R=tuple((w[i][0]+2*L,w[i][1])for i in ix[::-1])
  if sum(r for d,r in R)<3:continue
  A=tuple(x for i,x in enumerate(w)if i not in ix)
  s=(-1)**((sum(ix)-3*L-3)%2)
  for p in partitions(t):
   v=triple(R,p)*s*coeff(p)%P
   if v:
    for u,c in moves(A,p):out[u]+=v*c
 return tuple((u,c%P) for u,c in out.items()if c%P)
@cache
def bottom(w):
 b=len(w)-3
 deg=6*b+b*(b-1)//2
 t=len(w)*(len(w)-1)+sum(r for r,d in w)
 return tuple((v,c)for v in targets(b,t-3,5)if (c:=coefficient((0,1,2)+v,w)))
def van(x):return prod(b-a for a,b in combinations(x,2))%P
@cache
def smalldet(x,u):
 return sum(sgn(a)*prod(pow(z,e,P)for z,e in zip(x,a))for a in permutations(u))%P
@cache
def bottomat(w,x):
 d=van(x)*prod(pow(a,5,P)for a in x)%P
 return sum(c*smalldet(x,v)for v,c in bottom(w))*pow(d,-1,P)%P
@cache
def xpos(n,x):
 if not x:return int(n==0)
 return sum(pow(x[-1],k,P)*comb(4+k,4)*xpos(n-k,x[:-1])for k in range(n+1))%P
@cache
def yshift(q,d):
 if not q:return (((),d,1),)
 return tuple((u+(q[-1]+k,),m,(v*comb(20+k,20))%P)for k in range(d+1)
              for u,m,v in yshift(q[:-1],d-k))
@cache
def step(w,q):
 j=q[0];e=excess(w)
 out=defaultdict(int)
 for d in range(j+e+1):
  for u,v in reduce3(w,j-d):
   for a,m,r in yshift(q[1:],d):
    out[u,tuple(sorted(a)),m]+=v*r
 return tuple((u,a,m,v%P)for (u,a,m),v in out.items()if v%P)
@cache
def evaluate(w,x,q):
 if not q:return bottomat(w,x)
 return sum(v*xpos(m,x)*evaluate(u,x,z)for u,z,m,v in step(w,q))%P
def samples(b,alpha,W,V,bound=4,quiet=False):
 # V symmetric, affine variables x,y, one electron already at infinity
 k=b+11;r=b-1
 e=({2:2,3:3,4:5}[b]-alpha)
 names=[tuple(sorted(a)) for q,a in allwords(k,minimum(k)+e)]
 assert k in (13,14,15) and ((k==13 and 0<=e<=1) or (k==14 and 0<=e<=1) or (k==15 and 1<=e<=2))
 M=defaultdict(list);R=V.shape[1]
 for i,(X,Y)in enumerate(W):
  if X[-1]!=alpha+8 or Y[0]!=0:continue
  ps=tuple(2*r-y for y in Y[:0:-1])
  M[ps].append((X[:-1],V[i]))
 D=({2:0,3:1,4:4}[b]-alpha)
 # total x-degree after setting first y to zero + three y modes
 def mono(x,u):return sum(prod(pow(z,t,P) for t,z in zip(p,x))for p in set(permutations(u)))%P
 for u in range(0,bound+1):
  batch=[]
  for q in combinations_with_replacement(range(-2,2*r+1),3):
   if sum(q)+e!=u:continue
   t=D+2*r+sum(q)
   if t<0:continue
   for l,px in enumerate(combinations_with_replacement(range(t+1),r)):
    if sum(px)!=t:continue
    x=tuple(1+(53+991*l+32*n+131*n*l+47*l*l*n*n)%61001 for n in range(r))
    if len(set(x))<r:continue
    row=sum((mono(x,h)*v for h,v in M[q]),np.zeros(R,np.int64))%P
    vals=[evaluate(w,x,q) for w in names]
    batch.append(list(row)+vals)
  if batch:
   if not quiet:print('sample',b,alpha,'u',u,'size',len(batch),flush=True)
   yield np.array(batch,np.int64)

