"""Compare small excess boundary kernels with the four-species lower character.
Rows are those of the exterior boundary operation, without finite-multiplet cuts.
An unrestricted equality here only concerns this finite exterior boundary test.
"""
from functools import lru_cache as cache
from collections import defaultdict,Counter
from itertools import combinations
from math import prod,comb
P=65521
def cuts(h,r):
 if r==1:
  yield(h,)
  return
 for a in range(h+1):
  for b in cuts(h-a,r-1):yield (a,)+b
def check_binom(n,k):
 return comb(n,k) if n>=k>=0 else 0
def low_terms(m,h):
 for p,q,t,r in cuts(h,4):
  yield (p,q,t,r),((p,m-2-r-p),(q,m-q),(t,m+2-r-t),(r,m-p-t-3*r))
def low_dim(m,h):
 c=defaultdict(int)
 for ns,data in low_terms(m,h):
  c[ns[-1]]+=prod(check_binom(k+n,k) for k,n in data)
 return dict(sorted(c.items()))
@cache(None)
def gaussian(k,n,e):
 if e<0 or n<0:return 0
 if k==0:return int(e==0)
 if n==0:return int(e==0)
 return gaussian(k,n-1,e)+gaussian(k-1,n,e-n)
def weight(m,h,emax):
 result=[]
 terms=list(low_terms(m,h))
 maximum=max(sum(n*k for k,n in row) for ns,row in terms)
 for e in range(emax+1):
  count=0;by_r=Counter()
  for ns,data in terms:
   d=sum(n*k for k,n in data)
   assert not (maximum-d)%2
   rem=e-(maximum-d)//2
   if rem>=0:
    a=[1]+[0]*rem
    for k,n in data:
     a=[sum(a[j]*gaussian(k,n,u-j)for j in range(u+1)) for u in range(rem+1)]
    count+=a[-1];by_r[ns[-1]]+=a[-1]
  result.append((maximum-2*e,count,dict(sorted(by_r.items()))))
 return result
def local(h,e):
 # Vacuum j<=0 full and 3 physical positions for j=1,2.
 # Number occupied = 3(1-lo)+3-h.
 lo=-e-h-2; n=3*(2-lo)-h
 # displacement cost increasing, no disk cap at right
 def fill(j,n):
  return sum(j+i//3 for i in range(n))
 def options(start,k,rem):
  if k==0:
   if rem==0:yield ()
   return
  for j in range(start,start+rem+1):
   if sum((j+i)//3-start//3 for i in ())!=0:raise AssertionError()
   d=(j//3-(start//3)) # unused
   b=sum((j+i)//3-(start+i)//3 for i in range(k))
   if b>rem:break
   for tail in options(j+1,k-1,rem-b):
    yield ((j//3,j%3+1),)+tail
 # index differences can exceed e for same displacement
 def go(start,k,rem):
  if not k:
   if rem==0:yield ()
   return
  for j in range(start,start+3*rem+3):
   b=sum((j+i)//3-(start+i)//3 for i in range(k))
   if b>rem:break
   for tail in go(j+1,k-1,rem-b):yield ((j//3,j%3+1),)+tail
 return list(go(3*lo,n,e))
def sgn(xs):return (-1)**(sum(x>y for i,x in enumerate(xs) for y in xs[i+1:])%2)
@cache(50000)
def shift(w,e):
 if e==0:return {w:1}
 if not w:return {}
 # process from left using small total displacement
 u=w[0];V=defaultdict(int)
 for d in range(min(2,e)+1):
  v=(u[0]+d,u[1])
  for a,c in shift(w[1:],e-d).items():
   if v in a:continue
   b=(v,)+a
   sign=(-1)**(sum(x<v for x in a)%2)
   V[tuple(sorted(b))]+=sign*(1,-2,1)[d]*c
 return {k:v for k,v in V.items() if v!=0}
def contract(w):
 v=defaultdict(int)
 for i,(j,a) in enumerate(w):
  if j<1:continue
  for s in range(1,j+1):
   x=((s-2)*(s-3)//2,-(s-1)*(s-3),(s-1)*(s-2)//2)[a-1]
   if not x:continue
   for y,c in shift(w[:i]+w[i+1:],j-s).items():v[s,y]+=x*c*(-1)**i
 return {k:x%P for k,x in v.items() if x%P}
def rank(cols):
 piv={}
 for j,m in enumerate(cols):
  while m:
   k=max(m);x=m[k]
   if k not in piv:
    d=pow(x,-1,P);piv[k]={a:b*d%P for a,b in m.items()};break
   for a,b in piv[k].items():
    y=(m.get(a,0)-b*x)%P
    if y:m[a]=y
    else:m.pop(a,None)
 return len(piv)
if __name__=='__main__':
 import sys
 emax=int(sys.argv[1]) if len(sys.argv)>1 else 5
 for h in range(1,6):
  for e,(w,n,ns)in enumerate(weight(100,h,emax)):
   f=local(h,e)
   d=len(f)-rank(map(contract,f))
   print(h,e,len(f),d,n,ns,"" if n==d else "DIFFERENT",flush=True)

