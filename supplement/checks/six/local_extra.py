"""Additional exact tests for degree 12,13 and degree 18."""
from kel20 import *
def cv(v,x):
 # With pp=0, C at 0, after extracting prod x_j^3: degree 4 in 3 variables.
 R=[Q(0)]*9
 for i in range(1,6):
  R=add(R,value_AC(6,1,'c',(0,v+i,v+2*i,x)),(-1)**(i-1)*comb(5,i))
 return R
def rank12():
 V=[clear(value_AC(6,1,'pp',x))for x in points(4,12)]
 V.append(clear(CW(6,1,-1,1)))
 I,J=select(V)
 assert len(I)==8
 # u=0, v=1, the last single x=-1 or -2.
 # The reduced H(v,v,x)=v*(v-x)^2*(a*v+b*x).
 # Thus a=2R1-R2, b=R1-R2, where R1=H(1,1,-1)/4, R2=H(1,1,-2)/9.
 A=mul(cv(1,-1),F(1,4))
 B=mul(cv(1,-2),F(1,9))
 a=add(mul(A,2),B,-1)
 b=add(A,B,-1)
 u=[V[i] for i in I]
 g=det_poly(u+[clear(b)])
 checkpoly(g)
 assert not det_poly(u+[clear(add(mul(a,4),b,5))])
 print('k=6 d=12: b detects remaining direction, 4a+5b=0, det degree',g.degree(),flush=True)
def rank13():
 V=ppC(2)
 for t in [1,2,3,4]:
  V.append(clear(pW(2,-t)))
 I,J=select(V)
 assert len(I)==21
 g=det_poly([[V[i][j] for j in J]for i in I])
 checkpoly(g)
 print('k=6 d=13: pp,c,pT joint injective, det degree',g.degree(),flush=True)
def rank18():
 probe(7,0,('pc',),3)
if __name__=='__main__':
 assert __debug__
 rank12()
 rank13()
 rank18()
