# Historical countercheck only. Use pair_audit.py to compare both shift conventions.
from boundary import *
import verify_all as v
def two(seq,k=0):
 val=0
 for a in permutations(range(2)):
  for b in permutations(range(2)):
   x=[i+j for i,j in zip(a,b)]
   y=[t+d for t,(d,r) in zip(x,seq)]
   if min(y)<0:continue
   val+=sgn(a)*sgn(b)*prod(fall(t,r) for t,(d,r) in zip(x,seq))*(int(y[0]==k)-int(y[1]==k))
 return val
L=v.labels(11,1)

W=[]
for a,b,c in [(0,0,1),(0,0,2),(0,1,1),(0,0,3),(0,1,2),(0,0,4),(0,1,3),(0,2,2),(0,1,4),(0,2,3),(1,1,3),(1,2,2)]:
 T=[]
 for q in L:
  u={q:1}
  for i in [a,b,c]:u=collapse(u,i)
  T.append(u)
 for k in range((a+b+c+1)//2):
  V=[sum(s*two(op,k) for op,s in u.items()) for u in T]
  if a:continue
  W.append(V)
Z=sp.Matrix(W)
print('exact',Z.rank())
for e in [(1,1,3),(1,2,2)]:
 V=[]
 for q in L:
  u={q:1}
  for i in e:u=collapse(u,i)
  V.append(sum(s*two(op) for op,s in u.items()))
 W.append(V)
print('difference',sp.Matrix(W[:-2]+[[x-y for x,y in zip(*W[-2:])]]).rank())
assert Z.rank()==sp.Matrix(W[:-2]+[[x-y for x,y in zip(*W[-2:])]]).rank()==7
