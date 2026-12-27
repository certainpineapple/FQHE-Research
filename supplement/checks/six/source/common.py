"""Formal row labels, W on three variables."""
from itertools import permutations, combinations, product
from math import comb, prod, factorial
from functools import cache
from collections import defaultdict
from fractions import Fraction

BW=4
def sign(x):
 return (-1)**sum(i>j for i,j in combinations(x,2))
def fall(a,r):
 return prod(a-i for i in range(r))
def binom(a,r):return fall(a,r)//factorial(r)
def ds(k):
 return [-2,-1,-1][:k]+[i//3-1 for i in range(3,k)]
def delta(k):return sum(ds(k))
@cache
def labels(k,e):
 a=[(d,r)for d in range(-2,k//3+e+2)for r in range(3) if d+r>=0]
 def rec(i,t,left):
  if i==k:
   if left==0:yield ()
   return
  for j in range(t,len(a)):
   v=left+a[i][0]-a[j][0]
   if v<0:break
   for rest in rec(i+1,j+1,v):yield (a[j],)+rest
 return tuple(rec(0,0,e))
@cache
def index(k,e):return {v:i for i,v in enumerate(labels(k,e))}
def coeff(t,n):
 # D^r Delta^n / Delta^(n-1) at t. Only orders <=2 in each entry.
 Z={(0,0,0):prod(t[j]-t[i]for i,j in combinations(range(3),2))}
 for i,j in combinations(range(3),2):
  A=defaultdict(int)
  for r,c in Z.items():
   for a in range(3-r[i]):
    for b in range(3-r[j]):
     s=list(r);s[i]+=a;s[j]+=b
     A[tuple(s)]+=c*(-1)**a*binom(n,a+b)*comb(a+b,a)*Fraction(1,(t[j]-t[i])**(a+b))
  Z=A
 return {v:x*prod(factorial(r)for r in v) for v,x in Z.items()}
def triple(t,n):
 Z=coeff(t,n)
 def entry(rows):
  return sum(sign(s)*Z[tuple(rows[i][1]for i in s)]*prod(t[a]**sum(rows[i]) for a,i in enumerate(s))for s in permutations(range(3)))
 return [Fraction(entry(rows)) for rows in labels(3,1)]
def base(n):
 # W removes the K descendant of the leading d=-4 triple.
 A=triple((-1,0,1),n);B=triple((-4,-1,5),n)
 return tuple((1229*a-729*b)/500 for a,b in zip(A,B))
