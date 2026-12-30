from many_mixed import *
from many_look import read
def top(k,d):
 l=k+3;e=d-deg(k)
 vals={(2,1):-1,(3,1):1,(4,1):4,(5,1):9}
 H=gated(k,1,d,vals)
 with redirect_stdout(StringIO()):
  A=cap(l,e,1,3,4*k+d-{4:6,5:11,6:17}[k])
  if k>=5:A+=[read(k,d,i) for i in range(6)]
  W=arr(nmod_mat(fmpz_mat(A),P))@H.maps[0]%P
  V=H.maps[0]@ker(W)%P
 say('free',V.shape)
 assert V.shape[1]==1
 H.maps=[V];H.dim=V.shape[1]
 X=Parent(7,1,4,True,7,0,1,0,lambda *args:H,8,0)
 V=Parent(6,2,3,True,5,-1,0,1,lambda *args:H,5,0)
 T=Parent(7,2,3,True,7,-1,1,0,lambda *args:V,6,0)
 assert (X.dim,V.dim,T.dim)==(0,1,0)
if __name__=="__main__":
 assert __debug__
 top(6,15)
