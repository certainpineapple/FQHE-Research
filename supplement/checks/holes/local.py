"""Local restriction of compact D to two colliding free electrons. Delta=prod(x_j-x_i)."""
from collections import defaultdict, Counter
from itertools import permutations, product, combinations, combinations_with_replacement
from functools import cache
from math import prod, comb, factorial
import sympy as S
def sg(n):return (-1)**(n%2)
def inv(a):return sg(sum(u>v for j,v in enumerate(a)for u in a[:j]))
def shuff(a,b):return sg(sum(a[i]*b[j]for i in range(3)for j in range(i)))
def c2(n):return n*(n-1)//2
def cost(v):return c2(sum(v))+sum(c2(x)-r*x for r,x in enumerate(v))
def rows(v,ds=()):
 return tuple((r,i)for r,n in enumerate(v)for i in range(n))
def fall(x,n):return prod(x-i for i in range(n))
def signed_perm(n):return [(t,inv(t)) for t in permutations(range(n))]
P={k:signed_perm(k)for k in (3,4)}
def mul_rows(co,k,l):
 """Multiply alternant before differentiating by color k power sum, k=-1 means all."""
 out=Counter()
 for a,c in co.items():
  for i,(r,x)in enumerate(a):
   if k<0 or r==k:
    b=a[:i]+((r,x+l),)+a[i+1:]
    if len(b)==len(set(b)):out[tuple(sorted(b))]+=c*inv(b)
 return {u:c for u,c in out.items()if c}
@cache
def full3(a):
 s=0
 for p,i in P[3]:
  for q,j in P[3]:
   X=[x+y+t for x,y,(r,t)in zip(p,q,a)]
   Y=[x-r for x,(r,t)in zip(X,a)]
   s+= i*j*prod(fall(x,r)for x,(r,t)in zip(X,a))*prod(y-x for x,y in combinations(Y,2))//2
 return s
@cache
def one4(a):
 """x_0=0,x_1=x_2=x_3=1; divide by Delta4."""
 s=0
 for p,i in P[4]:
  for q,j in P[4]:
   X=[x+y+t for x,y,(r,t)in zip(p,q,a)]
   Y=[x-r for x,(r,t)in zip(X,a)]
   if Y.count(0)!=1:continue
   z=Y.index(0)
   s+= i*j*sg(z)*prod(fall(x,r)for x,(r,t)in zip(X,a))*prod(y-x for x,y in combinations(Y[:z]+Y[z+1:],2))//2
 return s
def moment(c,f):
 return sum(z*f(a) for a,z in c.items())
@cache
def one7(a,b):
 """y_2^{-b} at infinity, y_1=1 x=0. b=0,1 only."""
 s=0
 for ix in combinations(range(7),3):
  L=tuple(z for i,z in enumerate(a)if i not in ix)
  R=tuple((r,x+8) for i,(r,x)in enumerate(a)if i in ix)
  sign=sg(sum(ix)-15)
  rem=3+sum(x-r for r,x in R)-28+b
  if rem<0:continue
  v=moment({R:1},full3)
  for t in range(rem+1):
   assert t<=1 and rem-t<=1
   l={L:1};p={R:1}
   if t:l=mul_rows(l,-1,1);p=mul_rows(p,-1,-1)
   s+=sign*moment(p,full3)*moment(l,one4)*(-2)**t*(7*3)**(rem-t)
 return s
@cache
def block(j,e,U,w):
 """orientation j=2 e=2 b=0 => B, b=1 => C; w tuple power sums (r,k)."""
 if sum(k for r,k in w)!=-e-cost(tuple(t-j for t in U)):return 0
 a={rows(U):1}
 for k,l in w:a=mul_rows(a,k,l)
 if j==0:
  return sum(t*factorial(b[0][0])for b,t in a.items()if b[0][0]==b[0][1])
 if j==1:return moment(a,one4)
 raise ValueError()
T={'0':(1,0),'a':(1,1),'b':(1,2),'B':(2,2),'C':(2,2),'x':(0,0)}
def scalar(t,U,w):
 j,e=T[t]
 if t in ('B','C'):return one7(rows(U),int(t=='C')) if not w else 0
 return block(j,e,U,w)
def triples(k):
 for x in range(k+1):
  for y in range(k-x+1):
   yield x,y,k-x-y
def indeg(U,j):return cost(tuple(t-j for t in U))
def columns(J,d):
 for W in triples(3*J+2):
  g=d-indeg(W,J)
  if g<0:continue
  if g==0:yield W,()
  elif g==1:
   for r,n in enumerate(W):
    if n:yield W,((r,1),)
  elif g==2:
   for r,n in enumerate(W):
    if n>=2:yield W,((r,2),)
   for r,s in combinations_with_replacement(range(3),2):
    if W[r] and W[s]:yield W,((r,1),(s,1))
  else:raise ValueError()
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def sum_cross(U,V,i,j):
 """expansion of prod(1+y-x)^K in power sums of x and y. bidegrees i,j."""
 @cache
 def f(i,j):
  if not i and not j:return {((),()):S.Integer(1)}
  o=defaultdict(int)
  for p in range(i+1):
   for q in range(j+1):
    if not p+q:continue
    for r in range(3):
     for s in range(3):
      a=((r,p),)if p else ()
      b=((s,q),)if q else ()
      m=S.Rational(sg(q+1)*comb(p+q,p)*(2+int(r==s))*(1 if p else U[r])*(1 if q else V[s]),i+j)
      if m:
       for (u,v),w in f(i-p,j-q).items():
        o[(tuple(sorted(a+u)),tuple(sorted(b+v)))]+=m*w
  return o
 return f(i,j)
sum_cross=cache(sum_cross)
@cache
def Sexpand(V,w):
 d=Counter({((),()):1})
 for r,k in w:
  d1=Counter()
  for (a,b),z in d.items():
   d1[(a+((r,k),),b)]+=z
   d1[(a,b)]+=z*V[r]
   for t in range(1,k+1):d1[(a,b+((r,t),))]+=z*comb(k,t)
  d=d1
 return d
@cache
def pair(t,u,W,w):
 J,e=T[t]; K,l=T[u]
 out=0
 assert sum(W)==3*(J+K)+2
 for U in triples(3*J+1):
  V=tuple(x-y for x,y in zip(W,U))
  if min(V)<0:continue
  i=-e-indeg(U,J);j=-l-indeg(V,K)
  if min(i,j)<0:continue
  for (a,b),c in Sexpand(V,w).items():
   r=i-sum(k for h,k in a);s=j-sum(k for h,k in b)
   if min(r,s)<0:continue
   for (x,y),z in sum_cross(U,V,r,s).items():
    out+=shuff(U,V)*c*z*scalar(t,U,tuple(sorted(a+x)))*scalar(u,V,tuple(sorted(b+y)))
 return out
def table(J,d,tlist):
 co=list(columns(J,d))
 M=S.Matrix([[pair(t,u,W,w)for W,w in co]for t,u in tlist])
 print(J,d,tlist,'cols',len(co),'rank',M.rank(),'piv',M.T.rref()[1])
 print(M if d==-2 else M.T.nullspace())
 return co,M
if __name__=='__main__':
 for j in [1,2]:
  for U in triples(3*j+1):
   if indeg(U,j)==-2:
    print(U,scalar('b' if j==1 else 'B',U,()),scalar('C',U,())if j==2 else '')
 table(4,-2,['BB','BC','CC'])
 table(3,-2,['bB','bC','aB','aC','0B','0C'])
 table(2,-2,['bb','ab','aa','0b','xC'])
 table(2,-1,['bb','ab','aa','0b','xC','0a'])
 table(3,-1,['bB','bC','aB','aC','0B','0C'])

