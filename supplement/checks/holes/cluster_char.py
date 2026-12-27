"""Characters of the independent multi-point families, with one- and two-hole fields."""
from math import comb
from itertools import product
from boundary_test import cuts,gaussian
from collections import Counter
def branches(h):
 for t in range(h//2+1):
  for s in range(h//2+1-t):
   for p,q,l,r in cuts(h-2*s-2*t,4):
    x=-2-p-r-s-t;y=-q+r-s;z=2-l-r-t
    n=(p,q,l,r,s,t)
    const=(x-t,y-r,z-s-t,x-y+z-q-s-2*t,x+y-2-l-r-2*t,x+z-6-p-l-2*r-2*s-4*(t-1))
    yield n,tuple((v,k,c)for v,k,c in zip(n,(1,1,1,1,2,2),const)if v)
def dimensions(h,m):
 out=Counter()
 for n,R in branches(h):
  d=1
  for v,k,c in R:d*=comb(k*m+c+v,v)
  out[n[4],n[5]]+=d
 return out
def minimum(h):
 return min(sum(q*(q-1)//2+(2-i)*q for i,q in enumerate(Q))for Q in ((x,y,h-x-y)for x in range(-2,h+2)for y in range(-2,h+2)))
def weight(h,m,maximum=None):
 top=h*(m+1)-2*minimum(h)
 maximum=top//2 if maximum is None else maximum
 out=[0]*(maximum+1)
 for n,R in branches(h):
  K=sum(v*(k*m+c)for v,k,c in R)
  assert (top-K)%2==0 and top>=K
  e=maximum-(top-K)//2
  if e<0:continue
  col=[1]+[0]*e
  for v,k,c in R:
   col=[sum(col[j]*gaussian(v,k*m+c,t-j)for j in range(t+1))for t in range(e+1)]
  for i,x in enumerate(col):out[i+(top-K)//2]+=x
 return top,out
def multiplets(h,m):
 top,w=weight(h,m)
 return {top-2*i:c-(w[i-1]if i else 0)for i,c in enumerate(w)}
def certify():
 for h in (2,3):
  for m in (12,15,21,36):
   D=sum(dimensions(h,m).values())
   if h==2:assert D==8*m*m-12*m+4
   if h==3:assert D==64*comb(m,3)-32*comb(m,2)+80*m-128+16*m*m-92*m+138
   d=multiplets(h,m)
   assert D==sum((j+1)*v for j,v in d.items())
   assert min(d.values())>=0
 for h in [2,3,4,5]:
  top,A=weight(h,100,7)
  print(h,A,'multiplicities',[x-y for x,y in zip(A,[0]+A)])
 for h in [2,3]:
  for n,R in branches(h):
   if n[4] or n[5]:print(n,R)
if __name__=='__main__':certify()

