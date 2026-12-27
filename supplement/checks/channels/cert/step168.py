"""Exclude the first one-center order 50 at ten free electrons using only 26,27 spectator slots."""
from leading import *
from lift64 import raise25,combine,obstruction
def kap2(t,M):
 B,Y,K,U=assemble(t,25)
 d={141:222,142:364}[t]
 assert K.shape[1]==d
 X=dchunk(Y,K,np.uint16);del Y
 I0=[i for i,b in enumerate(B)if b[2]==2]
 W=rightnull(triple([B[i][3:]for i in I0],X[I0].astype(np.int32),3))
 print('12',t,'cap 25, E2 kernel upper bound',W.shape,flush=True)
 assert W.shape[1]=={141:42,142:100}[t]
 return B,dchunk(X,W,np.uint16)

def assemble168():
 M=probe(142)
 B2,V2=kap2(142,M)
 J=obstruction(142,B2,V2,M)
 B,V=kap2(141,M)
 B1,W=raise25(B,V)
 G=obstruction(142,B1,W,M)
 K=null(np.column_stack([J,G]))
 T=K[-V.shape[1]:]
 print('13/168 common obstruction',len(M),rk(J),rk(G),142-K.shape[1],K.shape,flush=True)
 assert [rk(J),rk(G),142-K.shape[1]]==[98,42,101]
 H=dchunk(V,T,np.uint16)
 A=K[:V2.shape[1]]
 C,X=combine(B2,dchunk(V2,A,np.uint16),B1,dchunk(W,T,np.uint16))
 U=np.vstack([X,H.astype(np.int64)*(-18*pow(27,-1,P)%P)%P]).astype('uint16')
 E=[b+(26,)for b in C]+[b+(27,)for b in B]
 return E,U
def check168(rec):
 E,U=assemble168()
 d=U.shape[1]
 T=np.eye(d,dtype=np.int64)
 for p in [27,26]:
  I0=[j for j,b in enumerate(E)if b[-1]==p]
  F=[E[j][:-1]for j in I0]
  X=U[I0]
  if p==27:
   T=marked(F,X,T,[(3,0),(4,4),(8,30)])
   assert T.shape[1]==15
  tsts=[(6,14),(7,21),(8,30),(9,40)]if p==27 else [(8,30)]
  A=unmarked(F,mm(X,T),tsts)
  T=mm(T,A)
  assert T.shape[1]==(5 if p==27 else 4)
 A=exactslot(13,168,27,E,U,T)
 slots=[(22,24,27),(22,25,26),(23,24,26)]
 assert set(A)==set(slots)
 (a,w),(b,y),(c,z)=[A[k]for k in slots]
 assert not np.any((27*w+25*y-23*z)%P)
 rec['slot168']=(27*a+25*b-23*c)%P
 rec['extra168']=a
 print('13/168 four candidates, two flux-independent tests from three slots',flush=True)
