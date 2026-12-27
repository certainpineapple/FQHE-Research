"""Seven-particle relative degree 19. All entries polynomial in p."""
from exact_eval import *
@cache
def descent(k,e):
 idx=index(k,e-1)
 V=[[0]*len(idx)for _ in labels(k,e)]
 for j,S in enumerate(labels(k,e)):
  for i,(d,r) in enumerate(S):
   if d+r==0:continue
   L=S[:i]+((d-1,r),)+S[i+1:]
   if len(set(L))==k:V[j][idx[tuple(sorted(L))]]+=sign(L)*(d+r)
 return V
@cache
def raiseV(k,e,m):
 A=labels(k,e);idx=index(k,e+1)
 V=[[Q(0)]*len(idx) for _ in A]
 for j,S in enumerate(A):
  for i,(d,r) in enumerate(S):
   for t,c in [(r,d-r+k-1-m),(r-1,r*(r+1+(p-1)*(k-1)+m))]:
    if not c:continue
    L=S[:i]+((d+1,t),)+S[i+1:]
    if len(set(L))==k:V[j][idx[tuple(sorted(L))]]+=sign(L)*c
 return V
def mult(A,v):
 return [qsum(x*b for x,b in zip(row,v) if x)for row in A]
def add(a,b,c=1):
 return [u+c*v for u,v in zip(a,b)]
def mul(a,c):
 return [u*c for u in a]
def CW(k,e,u,v):
 # k=6. At pp null, C(u) divided by prod diff^3 is polynomial in ordinary 3 variables degree 11+e+1-9=e+3.
 n=e+3
 ans=[Q(0)]*len(labels(k,e))
 for i in range(1,n+2):
  x=tuple(v+t*i for t in (1,2,3))
  assert u not in x
  V=value_AC(6,e,'c',(u,)+x)
  ans=add(ans,V,(-1)**(i-1)*comb(n+1,i))
 return ans
def kel19(X):
 # v6 unknown. v7=-D v6/7.
 R=[Q(0)]*len(labels(6,2))
 B=R
 J=raiseV(6,1,5);D=descent(6,2)
 for i,x in enumerate(X):
  dif=[z-x for z in X if z!=x]
  fac=prod(dif)**5
  V=Value([F(1,z)for z in dif])
  v=V.values(2)
  U=add(mult(D,mult(J,v)),v,7) # -7(J v7 - v6)
  W=mult(D,V.values(1)) # -7 v7
  R=add(R,U,fac)
  B=add(B,add(W,U,x),fac)
 return R,B
def tail19(X):
 H=[Q(0)]*len(labels(6,2))
 J=raiseV(6,1,5);D=descent(6,2)
 # z_j=1/x_j. In the values of v6,v7, Y_j=1/(1/x_j-1/x_i)=x_i x_j/(x_i-x_j).
 Z0=tuple(F(1,x)for x in X)+(F(0),)
 for z in Z0[:-1]:
  dif=[u-z for u in Z0 if u!=z]
  V=Value([1/y for y in dif])
  v=V.values(2)
  U=add(mult(D,mult(J,v)),v,7)
  W=mult(D,V.values(1))
  H=add(H,add(mul(W,1/z**2),U,-1/z),prod(dif)**5*prod(X)**5)
 return H
def check_tail(V):
 # Can use PP=0 to constrain L6d14.
 W=[r+[Z(0)]*len(labels(6,3)) for r in V]
 for X in points(4,28):
  W.append([Z(0)]*len(labels(6,2))+clear(value_AC(6,3,'pp',X)))
 print('joint',len(select(W)[0]))
 for i,X in enumerate(points(6,40)):
  W.append(clear(tail19(X)+Value(X).values(3)))
  r=len(select(W)[0])
  if r==70:break
 assert r==70
 I,J=select(W)
 print('joint rows',len(I),'sample points for (18c)',i+1,flush=True)
 g=det_poly([[W[i][j]for j in J]for i in I])
 print('deg',g.degree(),flush=True)
 checkpoly(g)
 print('Degree 19 joint map injective for all integers p>=3.',flush=True)
def test():
 V=[]
 for x in points(4,16):
  V.append(clear(value_AC(6,2,'pp',x)))
 print('pp',len(select(V)[0]))
 for x in points(2,6):
  V.append(clear(CW(6,2,-x[0],x[1])))
 print('pp,cw',len(select(V)[0]))
 for x in points(7,3):
  V+=[clear(u)for u in kel19(x)]
  print('pp,cw,kelvin',len(select(V)[0]))
 assert len(select(V)[0])==20
 check_tail(V)
if __name__=='__main__':
 assert __debug__
 test()

