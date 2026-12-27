"""Finite upper bound for degrees needed to generate leading modules over D coefficients.
The special fiber is D(z)=z^h."""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from fock import weight
from cluster_char import minimum
P=65521
packets=[(2,0,1),(1,1,2),(1,2,1),(1,2,2),(1,1,3),(1,2,3),(1,3,3),(1,2,4),(1,3,4),(1,1,4),(1,4,4),(0,3,4),(1,4,3),(1,2,5),(1,3,5)]
def mul(A,B):
 c=defaultdict(int)
 for p,x in A.items():
  for q,y in B.items():
   c[tuple(a+b for a,b in zip(p,q))]+=x*y
 return {k:v for k,v in c.items()if v}
def polyprod(A,B):
 C=[defaultdict(int)for j in range(len(A)+len(B)-1)]
 for i,X in enumerate(A):
  for j,Y in enumerate(B):
   for p,v in mul(X,Y).items():C[i+j][p]+=v
 return C
def poly(zero,i,n):return [{zero:1}]+[{zero[:i+k]+(1,)+zero[i+k+1:]:1}for k in range(n)]
def rels(h,a,b):
 z=(0,)*(a+b);unit=[{z:1}]
 A=poly(z,0,a);B=poly(z,a,b)
 R=defaultdict(list)
 for x,y,t in packets:
  if x>=y>=t:continue
  num=den=unit
  for u,n in ((A,x-y),(B,y-t)):
   for _ in range(abs(n)):
    if n>0:num=polyprod(num,u)
    else:den=polyprod(den,u)
  L=len(num)-len(den)+t*h
  if L<0:
   R[0].append(unit[0]);return R
  coeff=[]
  for n in range(L+len(den)):
   S=defaultdict(int)
   if n<len(num):S.update(num[n])
   for j in range(1,min(len(den),n+1)):
    for p,w in mul(den[j],coeff[n-j]).items():S[p]-=w
   s={k:v for k,v in S.items()if v}
   coeff.append(s)
   if n>L and s:R[n].append(s)
 return R
def add(v,q,c):
 for k,x in q.items():
  y=(v.get(k,0)+c*x)%P
  if y:v[k]=y
  else:v.pop(k,None)
def reduce_col(v,piv):
 v={k:x%P for k,x in v.items()if x%P}
 while v:
  k=max(v)
  if k not in piv:
   a=pow(v[k],-1,P)
   piv[k]={q:x*a%P for q,x in v.items()};return
  add(v,piv[k],-v[k])
def bounds(h,a,b,extra=False):
 w=tuple(range(1,a+1))+tuple(range(1,b+1))
 z=(0,)*(a+b)
 R=rels(h,a,b)
 @lru_cache(None)
 def words(n,i=0):
  if n<0:return []
  if i==len(w):return [()]if n==0 else []
  return [(u,)+v for u in range(n//w[i]+1)for v in words(n-u*w[i],i+1)]
 e0=weight((a,b-a,h-b))-minimum(h)
 ds=[];last=0
 for d in range(a*(2*h-a)+b*(2*h-b)+1+max(1,a,b)):
  piv={}
  for r,S in R.items():
   for p in words(d-r):
    for col in S:reduce_col({tuple(k+j for k,j in zip(p,q)):v for q,v in col.items()},piv)
  x=len(words(d))-len(piv)
  ds.append(x)
  if x:last=d
  if d>=max(1,a,b) and d-last>=max(1,a,b):break
 assert d-last>=max(1,a,b)
 return e0,ds[:last+1]
if __name__=='__main__':
 import sys
 for h in map(int,sys.argv[1:]):
  for a,b in product(range(4*h//3+1),repeat=2):
   e0,D=bounds(h,a,b)
   print(h,a,b,e0,e0+len(D)-1,D,flush=True)

