from itertools import combinations, product
from functools import lru_cache
from math import comb,prod
import sympy as s
p=s.Symbol('p')
# Coefficients of prod_(i<j)(1-z_i/z_j)^p for prescribed prefix transfers.
@lru_cache(None)
def transfers(u):
 n=len(u)+1
 if min(u,default=0)<0:return s.Poly(0,p)
 if not any(u):return s.Poly(1,p)
 if 0 in u:
  i=u.index(0)
  return transfers(u[:i])*transfers(u[i+1:])
 a=s.Poly(0,p)
 for v in product(range(u[0]+1),repeat=n-1):
  if sum(v)!=u[0]:continue
  rest=tuple(u[j]-sum(v[j:]) for j in range(1,n-1))
  if min(rest,default=0)<0:continue
  a+=transfers(rest)*s.Poly(prod(bino(t) for t in v),p)
 return a
@lru_cache(None)
def bino(t):
 return s.expand((-1)**t*s.prod(p-j for j in range(t))/s.factorial(t))
@lru_cache(None)
def routes(e):
 # shifts in a 6-particle block
 target=[0,0,0,1,1,1+e]
 result=[]
 for I in combinations(range(6),3):
  rem=[x for x in range(6) if x not in I]
  for last in ([None] if e==0 else rem):
   K=[] if e==0 else [last]
   J=[i for i in rem if i!=last]
   d=[0 if i in I else 1 if i in J else 2 for i in range(6)]
   perm=list(I)+J+K
   sign=(-1)**sum(a>b for j,a in enumerate(perm) for b in perm[j+1:])
   tau=tuple(sum(d[:j])-sum(target[:j]) for j in range(1,6))
   result.append((I,J,K,sign,tau))
 return result
def make_row(u,q,e=1):
 prefix=(0,)+tuple(u)+(0,)
 w=[(i-5)*q+j+prefix[i+1]-prefix[i] for i,j in enumerate([0,0,0,1,1,1+e])]
 def vand(S):return prod(w[b]-w[a] for a,b in combinations(S,2))
 row=[0]*(9 if e else 1)
 for I,J,K,sign,tau in routes(e):
  t=tuple(x-y for x,y in zip(u,tau))
  if min(t)<0:continue
  coeff=sign*(transfers(t).as_expr() if q==p else int(transfers(t).eval(q)))*vand(I)*vand(J)
  if not e:row[0]+=coeff;continue
  a,b=[w[i]-1 for i in J]
  c=w[K[0]]-1
  for i,x in enumerate([1,a+b,a*b]):
   for j,y in enumerate([1,c,c*(c-1)]):
    row[3*i+j]+=coeff*x*y
 return row

if __name__=='__main__':
 if not __debug__:raise SystemExit('Run without -O')
 from common import coeff, labels, sign
 from itertools import permutations
 from fractions import Fraction
 # The leading three-particle row is a polynomial in p of degree <= 5
 # after division by Delta^p. Verify seven interpolation points.
 t=(0,1,3)
 rows=labels(3,0)[0]
 for n in range(1,8):
  h=coeff(t,n)
  val=sum(sign(b)*h[tuple(rows[j][1]for j in b)]*prod(t[a]**sum(rows[j])for a,j in enumerate(b))for b in permutations(range(3)))
  assert val/6==Fraction(35*n*n*(n-2)*(n-1)*(3*n+1),54)
 print('Leading triple OK')
 val=make_row((0,0,0,0,2),p)[-1]
 assert s.expand(val-4*p**5*(p-2)*(p-1)*(3*p+1))==0
 print('physical coefficient',s.factor(val))
 print("Nonzero leading triple and last six-particle coefficient passed.")
