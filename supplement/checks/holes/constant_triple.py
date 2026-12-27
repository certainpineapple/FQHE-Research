from e4 import *
from decay_certificate import Piv
def coef(x,j):
 if j<0 or j>6:return 0
 w=[1]
 for y in x*2:w=[a-y*b for a,b in zip(w+[0],[0]+w)]
 return w[j]%P
def rows(r,bound=5):
 k=3*r+3
 names=[tuple(sorted(w))for q,w in allwords(k,minimum(k)+3)]
 for level in range(-3,bound+1):
  for j in combinations_with_replacement(range(-2,7),r-1):
   if sum(j)!=level:continue
   for i in range(1,(13+level)//2+3):
    x=(1,3+i,5+i*i)
    row=[evaluate(w,x,j) for w in names]+[(prod(coef(x,v)for v in (6,)+j)*(sum((a-b)**2 for a,b in combinations(x,2))))%P]
    yield j,x,row
def test(r,d=3):
 n=len(list(allwords(3*r+3,minimum(3*r+3)+3)));p=Piv(n+1);last=None

 for j,x,row in rows(r,d):
  if sum(j)!=last:
   last=sum(j);print('r',r,'level',last,'dim',p.dim(),'aug',n in p.p,flush=True)
  p.add({i:c for i,c in enumerate(row)if c})
  if p.dim()==0:break
 print('final',r,p.dim(),n in p.p,flush=True)
 assert p.dim()==0
 return p
if __name__=='__main__':
 import sys
 for r in map(int,sys.argv[1:] or [3]):test(r)

