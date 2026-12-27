"""Integer coefficients of the nine degree-72 columns. Standalone finite certificate."""
from itertools import combinations
from functools import lru_cache
from math import prod
P=65521
base=tuple((d,r)for d in range(-2,1)for r in range(3)if d+r>=0)
ops=[tuple(sorted(base+((1,(r+1)%3),(1,(r+2)%3),(2,s))))for r in range(3)for s in range(3)]
targets=[(0,1,2,5,8)+r for r in ((10,13,15,18),(10,13,16,17),(10,14,15,17),(11,12,15,18),(11,12,16,17),(11,13,14,18),(11,13,15,17),(12,13,14,17),(11,14,15,16))]
# each four-tuple must sum to 56
def sign(mask,j):return (-1)**((mask>>(j+1)).bit_count()%2)
def row(b,op):
 assert sum(b)==72 and len(set(b))==9
 choices=[[(1<<i,1<<p,1<<q,i,p,q,prod(x+t for t in range(1,r+1)))
       for i,(d,r)in enumerate(op) for p in range(9) if 0<=(q:=x-d-p)<=8]for x in b]
 @lru_cache(None)
 def f(A,B,C):
  if B>C:return f(A,C,B)
  if A==511:return 1
  s=0
  for i,p,q,I,U,V,w in choices[A.bit_count()]:
   if A&i or B&p or C&q:continue
   s+=w*sign(A,I)*sign(B,U)*sign(C,V)*f(A+i,B+p,C+q)
  return s
 v=f(0,0,0)
 f.cache_clear()
 return v
def rank(M):
 D=1;n=len(M[0]);k=0
 for j in range(n):
  i=next((a for a in range(k,len(M))if M[a][j]%P),None)
  if i is None:continue
  if i!=k:M[i],M[k]=M[k],M[i];D=-D
  D=D*M[k][j]%P
  for a in range(k+1,len(M)):
   t=M[a][j]*pow(M[k][j],-1,P)%P
   M[a]=[(u-t*v)%P for u,v in zip(M[a],M[k])]
  k+=1
 return k,D
if __name__=='__main__':
 A=[[row(b,g)%P for g in ops]for b in targets]
 for b,a in zip(targets,A):print(b,a)
 print('rank,det',rank(A))

