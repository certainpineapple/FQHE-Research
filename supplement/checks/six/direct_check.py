"""Independent small cross-check. Direct rectangular jets on the *unreduced* Vandermonde.
For each column, extract coefficients of the shifted input before any coincidences.
All arithmetic here is modulo 65521. This check is not used to extend finite data.
"""
import numpy as np
import os
from itertools import combinations, product
from math import factorial,comb,prod
from fractions import Fraction as R
from functools import cache
import exact_eval as ex
from jets import mat
from kelvin import raiseV,descent,mult
from time import perf_counter
M=65521
def rem(x):
 x=R(int(x.numerator),int(x.denominator))
 return (int(x.numerator)*pow(int(x.denominator),-1,M))%M
def delt(Z):
 return prod(y-x for x,y in combinations(Z,2))
def arr(x):
 return np.array(x,dtype=np.int64)
def vand(P,Z):
 # Full jet type (3,)*k with one last dimension for sampling.
 k=len(Z);n=len(Z[0])
 J=np.zeros((3,)*k+(n,),dtype=np.int64)
 J[(0,)*k]=1
 for i,j in combinations(range(k),2):
  diff=(Z[j]-Z[i])%M
  power=[np.ones(n,dtype=np.int64)]
  for _ in range(P):power.append((power[-1]*diff)%M)
  H=np.zeros_like(J)
  for a,b in product(range(3),repeat=2):
   if a+b>P:continue
   u=[slice(None)]*k;v=u[:]
   u[i]=slice(a,None);u[j]=slice(b,None)
   v[i]=slice(None,3-a);v[j]=slice(None,3-b)
   c=comb(P,a+b)*comb(a+b,a)*(-1)**a
   H[tuple(u)]+=J[tuple(v)]*power[P-a-b]*c
  J=H%M
 return J
def determinant(S,J,Z):
 # Apply r! [h^r] (z+h)^(d+r) to a jet slot, expanding over choices
 # of row i assigned to the current column. States sharing the unused
 # rows are added only after the preceding differentiation is complete.
 k=len(S)
 states={tuple(range(k)):J}
 for z in Z:
  powers=[np.ones_like(z)]
  for _ in range(max(d+r for d,r in S)):powers.append((powers[-1]*z)%M)
  D={}
  for unused,H in states.items():
   for a,i in enumerate(unused):
    d,r=S[i];m=d+r
    V=0
    for l in range(max(0,-d),r+1):
     V=V+factorial(r)*comb(m,r-l)*powers[d+l]*H[l]
    key=unused[:a]+unused[a+1:]
    D[key]=D.get(key,0)+(-1)**a*V
  states={k:v%M for k,v in D.items()}
 return states[()]
def raw(P,seq,X):
 Z=[arr(x)%M for x in X]
 assert all(max(d+r for d,r in S)<=10 for S in seq)
 J=vand(P,Z)
 return [determinant(S,J,Z)for S in seq]
@cache
def lag(d,t):
 # Coefficient of eps^t by Lagrange interpolation at 0,1,...,d.
 H=[1]
 for i in range(d+1):
  H=[(a-i*b)%M for a,b in zip([0]+H,H+[0])]
 ans=[]
 for i in range(d+1):
  c=0
  for j in range(d,t-1,-1):
   c=(H[j+1]+i*c)%M
  den=factorial(i)*factorial(d-i)*(-1)**(d-i)
  ans.append(c*pow(den,-1,M)%M)
 return arr(ans)
def sample(P,seq,S,D,cn,ct):
 # S entries are (base,direction,power of eps).
 d=cn*D
 vals=[]
 for start in range(0,d+1,40):
  u=arr(range(start,min(start+40,d+1)))
  X=[(v+w*u**a)%M for v,w,a in S]
  vals.append(arr(raw(P,seq,X)))
 return (np.concatenate(vals,axis=1)@lag(d,ct))%M
def ac(P,k,e,U,W,X,B=False,idx=None):
 seq=ex.labels(k,e)
 if idx is None:idx=range(len(seq))
 seq=[seq[i]for i in idx]
 c=3 if B else 1
 S=[(u,t,c)for u in U for t in (0,1,3)]+[(w,t,c)for w in W for t in (0,1)]
 groups=[(u,3)for u in U]+[(w,2)for w in W]
 if B:S+=[(0,0,1),(0,1,1)];groups.append((0,2))
 S+=[(x,0,1) for x in X]
 assert k==len(S)
 D=P*comb(k,2)+ex.delta(k)+e
 n=len(U)*(3*P-4)+len(W)*(P-3)
 values=sample(P,seq,S,D,c,c*n+(P-1 if B else 0))
 f=R(-6**P*35*P*P*(P-2)*(P-1)*(3*P+1),54)**len(U)*(P*(P-1)*(P-2))**len(W)
 if not B:
  f*=delt(X)**(P-1)
  f*=prod((b-a)**(u*v*P)for (a,u),(b,v)in combinations(groups,2))
  f*=prod((x-y)**(u*P)for x in X for y,u in groups)
  ref=[rem(v(P))for v in ex.value_AC(k,e,'c'*len(U)+'p'*len(W),(*U,*W,*X))]
 else:
  # In jets.mat, measurements also divide the stated extra group differences.
  groups+=[(x,1)for x in X]
  f*=prod((b-a)**(u*v*(P-1))for (a,u),(b,v)in combinations(groups,2))
  z=(0,0)+X
  f*=prod((b-a)**14 for a,b in combinations(U,2))*prod((b-a)**6 for a,b in combinations(W,2))
  f*=prod((u-w)**9 for u in U for w in W)*prod((u-x)**3 for u in U for x in z)*prod((w-x)**2 for w in W for x in z)
  ref=[rem(v)for v in mat(k,e,P,U,W,True,X)]
 expected=[rem(f)*ref[i]%M for i in idx]
 assert list(values)==expected,(P,k,e,U,W,X,B,values,expected)
 print('ACB',P,k,e,len(U),len(W),B,'columns',len(seq),'OK',flush=True)
def checkW(P,k,e,X):
 seq=ex.labels(k,e)
 D=P*comb(k,2)+ex.delta(k)+e
 total=0
 for t,a in [((-1,0,1),1229),((-4,-1,5),-729)]:
  S=[(0,b,1)for b in t]+[(x,0,1)for x in X]
  v=sample(P,seq,S,D,1,3*P-3)
  total=(total+v*(a*pow(delt(t),1-P,M)%M))%M
 f=R(-3*P*(3*P-1)*500,10)*delt(X)**(P-1)*prod(x**(3*P) for x in X)
 ref=[rem(v(P))*rem(f)%M for v in ex.value_W0(k,e,X)]
 assert list(total)==ref,(P,k,e,total,ref)
 print('W',P,k,e,len(seq),'OK',flush=True)
def jk(P):
 # Test the formal D and J matrices using directional derivatives of the
 # *unreduced* determinant and removing the derivative of Delta^(p-1) afterwards.
 k=6;X=(1,2,4,7,8,12);e=1
 H=ex.Value(X)
 v=mult(raiseV(6,e,5),H.values(e+1))
 w=mult(descent(6,e),H.values(e-1))
 S=ex.labels(k,e)
 D=P*comb(k,2)+ex.delta(k)+e
 for a,ref in [(0,w),(2,v)]:
  Z=[(x,x**a,1)for x in X]
  raw_d=sample(P,S,Z,D,1,1)
  if a:
   scale=(5+(P-1)*(k-1))*sum(X)
   raw_d=(raw_d-scale*sample(P,S,Z,D,1,0))%M
  expected=[rem(u(P))*pow(delt(X),P-1,M)%M for u in ref]
  assert list(raw_d)==expected,(a,raw_d,expected)
 print('translation and projective vector fields',P,'OK',flush=True)
def run():
 assert __debug__
 tm=perf_counter()
 for P in (3,4):
  jk(P)
  ac(P,5,2,(),(3,),(1,2,4))
  ac(P,6,2,(1,),(2,),(4,))
  ac(P,6,1,(4,),(),(1,2,6))
  ac(P,6,0,(),(1,2),(),True)
  ac(P,7,0,(1,),(2,),(),True)
  ac(P,7,0,(),(1,2),(3,),True)
  checkW(P,4,1,(2,))
  checkW(P,5,2,(1,3))
  if os.environ.get('JAIN_EXTRA_DIRECT')=='1':
   checkW(P,6,3,(1,3,5))
   ac(P,6,3,(),(0,),(1,3,4,7))
   ac(P,7,0,(),(1,2,3),(4,))
   ac(P,9,1,(1,2),(),(3,4,5))
   ac(P,9,1,(),(1,2,3),(4,5,6))
 print('All direct coefficient checks passed.',round(perf_counter()-tm,2),'s',flush=True)
if __name__=='__main__':run()
