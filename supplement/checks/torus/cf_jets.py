"""Integer polynomials for confluent CF blocks, J-side derivative normalized to 1."""
from itertools import permutations,product
from collections import defaultdict
from math import comb,prod,factorial
def sign(a):return (-1)**sum(x>y for j,x in enumerate(a)for y in a[j+1:])
def fall(n,k):return prod(n-i for i in range(k))
def mul(P,Q):
 v=[0]*(len(P)+len(Q)-1)
 for i,x in enumerate(P):
  for j,y in enumerate(Q):v[i+j]+=x*y
 return v
def coeffs(rows,sym1=False):
 n=len(rows);P=list(permutations(range(n)))
 out=defaultdict(lambda:[0]*(1+sum(r for r,m in rows)))
 for a,b in product(P,repeat=2):
  for d in (range(n) if sym1 else (-1,)):
   v=[sign(a)*sign(b)]
   x=[]
   for j,(r,m) in enumerate(rows):
    u=a[j]+b[j]+int(j==d)
    x.append(u+m-r)
    v=mul(v,[(-1)**k*comb(r,k)*fall(m,k)*fall(u,r-k) for k in range(r+1)])
   if min(x)<0 or len(set(x))<n:continue
   sg=sign(x)
   r=out[tuple(sorted(x))]
   for j,y in enumerate(v):r[j]+=sg*y
 return {a:b for a,b in sorted(out.items()) if any(b)}
if __name__=='__main__':
 import sympy as s
 R=s.Symbol("R")
 def poly(a):return s.factor(sum(x*R**j for j,x in enumerate(a)))
 a=[(1,0),(2,1)];b=[(0,0),(1,1),(2,2)]
 c=lambda w,s1=False:poly(coeffs(w,s1).get((0,1,2),[0]))
 M=s.Matrix([[c([(2,0),x,y]) for y in b]for x in a])
 print(M,flush=True)
 print('det minors:',[s.factor(M[:,i:i+2].det()) for i in (0,1)],flush=True)
 print('J1:',c([(2,0),*a],True),flush=True)
 for layer in range(3):
  C=coeffs([(r,m) for r in range(3) for m in range(2-int(r==layer))])
  print(layer,len(C),[(k,poly(v))for k,v in list(C.items())[:4]],flush=True)

