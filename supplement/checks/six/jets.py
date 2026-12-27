"""Exact small coincidence maps in the right-ordered row basis.
Groups are C, A, B, S in that order. A is a leading two-particle residue.
C is the leading three-particle coefficient, B the ordinary coincident pair
with center fixed at zero; S is a single. No C or A constant is needed.
"""
from common import labels,fall,sign
from itertools import combinations,product
from math import comb,prod,factorial
from functools import cache
from fractions import Fraction as Q
from collections import defaultdict
def bn(x,a):
 return fall(x,a)//factorial(a) if a>=0 else 0
@cache
def lap(seq,k):
 out=[]
 for inds in combinations(range(len(seq)),k):
  sg=(-1)**(sum(inds)-k*(k-1)//2)
  out.append((sg,tuple(seq[i] for i in inds),tuple(s for j,s in enumerate(seq) if j not in inds)))
 return out
@cache
def split(seq,r,a,b):
 if r+a+b==0:
  return [(1,(),(),(),seq)]
 k=3 if r else 2
 out=[]
 for s,L,R in lap(seq,k):
  if r and sorted(o for d,o in L)!=[1,2,2]:continue
  if not r and a and sum(o for d,o in L)<3:continue
  if not r and not a and sum(d for d,o in L)>-1: continue
  for t,U,W,V,X in split(R,r-1 if r else 0,a-int(not r and a>0),b-int(not r and not a)):
   out.append((s*t,(L,)+U if r else U,(L,)+W if not r and a else W,L if not r and not a else V,X))
 return out
def acval(rows,p,y):
 if len(rows)==2:
  (d,r),(e,s)=rows
  x=d+r;z=e+s
  if r+s==3:return 2*(-1)**r*y**(x+z)
  return (p+1)*(z-x)*y**(x+z-1)
 j=next(i for i,(d,r) in enumerate(rows)if r==1)
 x,z=[d+r for d,r in rows if r==2]
 return (-1)**j*(z-x)*y**(sum(d+r for d,r in rows)-1)
@cache
def evaltail(V,X,p,U,W,Z):
 a=[(y,3)for y in U]+[(y,2)for y in W]
 assert len(X)==len(Z)<=1
 q=-1-sum(d for d,r in V) if V else 0
 assert q in (0,1,2)
 # [b^j] cross terms from the centers and from a possible single
 def series(b):
  g=[1,0,0]
  for y,l in b:
   g=[sum(g[i-j]*bn(l*p,j)*Q(-1,y)**j for j in range(i+1)) for i in range(3)]
  return g
 co=series(a)
 def tail(b):
  if not X:return int(b==0)
  ((d,r),)=X
  x=Z[0];m=d+r-b+p*(2 if V else 0)
  scalar=x**(d+r)*Q(-1,x)**b
  terms=[(x,m)]+[(x-y,p*l)for y,l in a]
  h=sum(Q(t,v) for v,t in terms)
  return scalar*(1 if r==0 else h if r==1 else h*h-sum(Q(t,v*v) for v,t in terms))
 if not V:return tail(0)
 # two assignments for the B pair
 ret=0
 for (d,r),(e,s),sg in [(V[0],V[1],1),(V[1],V[0],-1)]:
  for i in range(q+1):
   if -d-i<0: continue
   z=sg*factorial(r)*fall(p-1+s,s)*(-1)**(-d-i)*bn(p,-d-i)
   for j in range(i+1):
    for k in range(q-i+1):
     ret+=z*co[i-j]*co[q-i-k]*bn(p,j)*bn(p,k)*tail(j+k)
 return ret
def unit(S,p,U=(),W=(),B=False,Z=()):
 v=0
 for sg,u,w,a,x in split(S,len(U),len(W),int(B)):
  h=prod(acval(rows,p,y)for rows,y in zip(u+w,U+W))
  if h:v+=sg*h*evaltail(a,x,p,U,W,Z)
 # divide by Delta^(p-1) and by the known cross factors
 centers=[(x,3)for x in U]+[(x,2)for x in W]+([(0,2)]if B else [])+[(x,1)for x in Z]
 num=prod((y-x)**(k*l)for (x,k),(y,l)in combinations(centers,2))
 single=((0,0) if B else ())+Z
 den=prod((y-x)**14 for x,y in combinations(U,2))*prod((y-x)**6 for x,y in combinations(W,2))*prod((x-y)**9 for x in U for y in W)*prod((x-y)**3 for x in U for y in single)*prod((x-y)**2 for x in W for y in single)
 return Q(v*num,den)
def mat(n,e,p,U=(),W=(),B=False,Z=()):
 assert n==3*len(U)+2*len(W)+2*B+len(Z)
 return [unit(S,p,U,W,B,Z) for S in labels(n,e)]

