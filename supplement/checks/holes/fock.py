"""Local operator algebra. Coefficients are divided by powers of integers below the truncation only."""
from math import prod, factorial
from collections import Counter,defaultdict
from functools import lru_cache as cache
from itertools import product
from fractions import Fraction
from sys import argv
P=65521
def weight(q):return sum(a*(a-1)//2+(2-i)*a for i,a in enumerate(q))
def quality(q):return -(q[1]+2*q[2]),-q[1]
def data(h,e):
 a=h//3+2
 q0=min(((x,y,h-x-y) for x in range(a-4,a+1) for y in range(a-4,a+1)),key=weight)
 d=e+weight(q0)
 k=int((2*e+4)**0.5)+4
 return [(q,d-weight(q)) for x in range(h//3-k,h//3+k+1) for y in range(h//3-k,h//3+k+1) if weight(q:=(x,y,h-x-y))<=d]
@cache(None)
def parts(n,mi=1):
 if n==0:return [()]
 return [(i,)+tail for i in range(mi,n+1)for tail in parts(n-i,i)]
@cache(None)
def multi(n):
 return [(a,b,c) for i in range(n+1) for j in range(n-i+1) for a in parts(i)for b in parts(j)for c in parts(n-i-j)]
def flatten(a):return tuple(tuple(sorted(v))for v in a)
def join(w,t):return tuple(tuple(sorted(a+b)) for a,b in zip(w,t))
@cache(None)
def expansion(i,l):
 return [(t,Fraction(prod((2+(r==i))**len(x) for r,x in enumerate(t)),
           prod(prod(x)*prod(factorial(b)for b in Counter(x).values()) for x in t))) for t in multi(l)]
@cache(None)
def deletions(a):
 if not a:return [((),0,1)]
 x=a[-1]
 return [(u+b,k+t,w*m) for u,k,w in deletions(a[:-1]) for b,t,m in [((x,),0,1),((),x,-1)]]
def column(q,w):
 out=defaultdict(int)
 for i in range(3):
  a=tuple(t+(i==j)for j,t in enumerate(q))
  sign=(-1)**(sum(q[:i])%2)
  for l,k,m in deletions(w[i]):
   v=w[:i]+(l,)+w[i+1:]
   for j in range(k-q[i]):
    p=q[i]+j-k
    c=m*sign*prod(p-u for u in range(i))
    for t,u in expansion(i,j):
     out[(a,p-i,join(v,t))]+=c*u
 return {k:v for k,v in out.items() if v}
def add(m,w,c,mod):
 for k,x in w.items():
  n=m.get(k,0)+c*x
  if mod:n%=mod
  if n:m[k]=n
  else:m.pop(k,None)
def kernel(h,e,mod=P,ret=False):
 qs=sorted(data(h,e),key=lambda u:quality(u[0]))
 piv={};ans=[];cnt=Counter()
 for q,l in qs:
  for s in multi(l):
   v=column(q,s)
   if mod:
    v={k:a for k,x in v.items() if (a:=x.numerator*pow(x.denominator,-1,mod)%mod)}
   if ret:g={(q,s):1}
   while v:
    a=max(v,key=lambda u:(quality(u[0]),u[1],u[2]))
    if a not in piv:
     inv=pow(v[a],-1,mod) if mod else Fraction(1,v[a])
     piv[a]=(v,inv,g if ret else None)
     break
    row,inv,y=piv[a]
    c=(-v[a]*inv)%mod if mod else -v[a]*inv
    add(v,row,c,mod)
    if ret:add(g,y,c,mod)
   if not v:
    cnt[q]+=1
    if ret:ans.append(g)
 return cnt,ans
if __name__=='__main__':
 h=int(argv[1]);n=int(argv[2])
 for e in range(n+1):
  cnt,V=kernel(h,e,0 if 'exact' in argv else P,'vectors' in argv)
  print(h,e,sum(cnt.values()),dict(cnt),flush=True)
  if V and e==n:
   for a in V:
    print('---')
    for x,c in sorted(a.items(),key=lambda u:quality(u[0][0]),reverse=True):print(x,c)

