"""Small exact sanity checks for sphere.md. The proof does not use these examples."""
from math import comb, factorial,prod
from itertools import combinations
import sympy as sp
if not __debug__:raise RuntimeError('Enable assertions')
def mul(A,B):
 C=[0]*(len(A)+len(B)-1)
 for i,a in enumerate(A):
  for j,b in enumerate(B):
   C[i+j]+=a*b
 return C
def power(a,b,n):return [comb(n,j)*a**(n-j)*b**j for j in range(n+1)]
def rem(A,B):
 assert B[0]==1
 r=A.copy()
 for i in range(len(r)-len(B)+1):
  for j in range(1,len(B)):r[i+j]-=r[i]*B[j]
 assert not any(r[len(r)-len(B)+1:])
def sample(w,u):
 # q=Delta^u, u odd. Each coefficient in G is [X^(D-j) Y^j].
 k=len(w);m=comb(k,2)*u;R=12*k*k;b=12*k
 F=m+R+11;D=k*F-2*m
 L=(k-2)*(m+R)
 val=prod((b-a)**u for a,b in combinations(w,2))
 c=[1];G=[val];B=[1]
 for a in w:
  c=mul(c,power(-a,1,b))
  G=mul(G,power(1,a,F-u*(k-1)))
  B=mul(B,power(1,a,F-m-(k-1)*b))
 assert len(G)==D+1 and len(B)==D-R-L+1
 A=G.copy()
 for a in w:
  for _ in range(b):
   d=len(A)-1
   A=[(i+1)*A[i+1]-a*(d-i)*A[i] for i in range(d)]
 assert any(A[:L+1])
 rem(A,B)
 # Evaluate the same coefficients through normalized descendant moments.
 from fractions import Fraction
 vals=[Fraction(x,comb(D,j)) for j,x in enumerate(G)]
 for t in range(L+1):
  lhs=sum(x*vals[t+j] for j,x in enumerate(c))*comb(D-R,t)*(factorial(D)//factorial(D-R))
  assert lhs==A[t]
 print('B9, k m F L',k,m,F,L,'nonzero and divisible')
def local():
 a,b,c=sp.symbols('a b c');v=[a,b,c]
 d=prod(y-x for x,y in combinations(v,2))
 from itertools import permutations
 f=0
 for r in permutations(range(3)):
  sign=(-1)**sum(y<x for x,y in combinations(r,2))
  f+=sign*sp.diff(d**2,*zip(v,r))
 assert sp.expand(f-132*d)==0
 x=sp.Symbol('x');w=(2,3,7)
 B=prod(x-a for a in w);G=B**6
 for r in range(3):
  coeff=[sp.cancel(B**12*comb(r,j)*sp.diff(1/G,x,r-j)) for j in range(r+1)]
  for j,h in enumerate(coeff):
   assert sp.rem(h,B**4,x)==0
   assert sp.degree(h,x)<=6*len(w)-r+j
  test=x**7+3*x**2-2
  assert sp.expand(sum(h*sp.diff(G*test,x,j) for j,h in enumerate(coeff))-B**12*sp.diff(test,x,r))==0
 print('spectator determinant and active rows checked')
def thresholds(T):
 ns=[]
 for k in range(2,11):
  l=4*k
  s=l*(l-1)-1+sum(i//3-1 for i in range(l))
  A=33*k*k-15*k+T+(k-2)*(T+12*k*k)
  n=max((A+11)//7,7*(4*k+A-s)+38)
  F=7*n-5
  assert F>=A and F-T>12*k*k and A>=s
  ns.append(n)
 return ns
if __name__=='__main__':
 local()
 for w,u in [((2,5),3),((2,-1,4),1),((2,3,5,7),3)]:sample(w,u)
 base=[430,1683,4308,8816,15711,25490,38664,55737,77206]
 assert thresholds(0)==base
 for T in (1,94,95,101,1000000):
  assert thresholds(T)==[v+7*(k-1)*T for k,v in enumerate(base,2)]
 assert thresholds(94)==[1088,2999,6282,11448,19001,29438,43270,61001,83128]
 print('thresholds at 94',thresholds(94))
