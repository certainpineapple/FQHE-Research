"""Exact stable exterior boundary. Run with python -B edge.py 2 3 -e 7.
The rank reduction uses primitive integer columns only. No modular lifting.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from math import gcd,comb
from argparse import ArgumentParser
from boundary_test import weight,low_dim
def basis(h,e):
 # first empty displacement u with w vacancies at the right of a compact column.
 u=(3-h)//3+1
 # There are 3e+(3-h)%3 occupied rows at j>=u-e. At e=0 a full shell leaves no row.
 lo=u-e
 # retaining at least one row below u covers removal followed by a raising of the others
 lo-=1
 n=3*(1-lo)+3-h
 def gen(t,k,r):
  if k==0:
   if r==0:yield ()
   return
  for j in range(t,t+3*r+3):
   # cost of shifting every remaining selection up to j
   a=sum((j+i)//3-(t+i)//3 for i in range(k))
   if a>r:break
   for s in gen(j+1,k-1,r-a):
    yield (j,)+s
 return list(gen(3*lo,n,e))
@lru_cache(maxsize=12000)
def slides(w,e):
 if not e:return ((w,1),)
 if not w or e>2*len(w):return ()
 v=Counter()
 for i,z in enumerate((1,-2,1)[:e+1]):
  x=w[0]+3*i
  for a,c in slides(w[1:],e-i):
   if x in a:continue
   j=0
   while j<len(a) and a[j]<x:j+=1
   v[a[:j]+(x,)+a[j:]]+=z*c*(-1)**j
 return tuple((k,x) for k,x in v.items()if x)
def contract(w):
 d=Counter()
 for i,r in enumerate(w):
  j,a=divmod(r,3)
  for s in range(1,j+1):
   t=((s-2)*(s-3)//2,-(s-1)*(s-3),(s-1)*(s-2)//2)[a]*(-1)**i
   if t:
    for q,x in slides(w[:i]+w[i+1:],j-s):d[(s,q)]+=t*x
 return {k:t for k,t in d.items()if t}
def rank(cols):
 piv={}
 size=0
 for m in cols:
  while m:
   k=max(m)
   if k not in piv:
    piv[k]=m
    size=max(size,len(m))
    break
   row=piv[k]
   x,y=m[k],row[k]
   g=gcd(x,y)
   x//=g;y//=g
   if y!=1:m={i:v*y for i,v in m.items()}
   for a,b in row.items():
    v=m.get(a,0)-x*b
    if v:m[a]=v
    else:m.pop(a,None)
   if m:
    g=gcd(*m.values())
    if g>1:m={i:v//g for i,v in m.items()}
 return len(piv),size
def check(h,e):
 w=weight(4*e+5*h+40,h,e)
 last=0;last_diff=0
 print('h e columns rank kernel m0 conventional+X remainder new_multiplets',flush=True)
 for i,(L,k,by) in enumerate(w):
  b=basis(h,i)
  r,s=rank(contract(a) for a in b)
  d=len(b)-r;diff=d-k
  assert diff>=last_diff and d>=last
  print(h,i,len(b),r,d,by.get(0,0),k,diff,diff-last_diff,flush=True)
  last=d;last_diff=diff
  slides.cache_clear()
if __name__=='__main__':
 p=ArgumentParser()
 p.add_argument('h',type=int,nargs='+')
 p.add_argument('-e',type=int,default=6)
 args=p.parse_args()
 for h in args.h:check(h,args.e)

