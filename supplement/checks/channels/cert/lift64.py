"""Auxiliary tests on thirteen-particle leading coefficients for the three-row ten-body proof.
The only q7 inputs are reconstructed by replay.py.
"""
from fuse import *

def obstruction(t,B,V,M):
 assert t in (140,141,142)
 # t=140: DV=0. t=141,142: D^2V=0. The C++ routine checks this.
 out=np.zeros((len(M),V.shape[1]),np.int32)
 cj=ct.CDLL(str(here/('obstruction.dll' if sys.platform=='win32' else 'obstruction.so')))
 bound(cj.cross,[ct.c_int,ct.c_int,I,S16,ct.c_int,ct.c_int,I,I,ct.c_int])
 A=(1<<np.array(B,dtype=np.int32)).sum(axis=1).astype(np.int32)
 assert A.max()<(1<<26) and all(sum(b)==t for b in B)
 cj.cross(t,len(V),A,np.ascontiguousarray(V,np.uint16),V.shape[1],len(M),M,out,(-pow(27,-1,P))%P)
 return out.astype('int64')%P

def lifted_D(M):
 # Columns 1..70 from ordinary D(12,140), satisfying high-exponent consistency.
 Y=np.load(here/'ref'/'v140.npz')
 B=Y['B'];X=Y['X'];K=np.load(here/'ref'/'U166.npy')
 assert X.shape[1]==82 and K.shape==(82,70)
 i=B[:,-1]<25
 S=np.asarray((1<<B[i]).sum(axis=1)+(1<<25),np.int32)
 Z=dchunk(X[i],K,np.int32)
 assert len(set(S.tolist()))==len(S) and all(0<=e<(1<<26)for e in S)
 lib=ct.CDLL(str(here/'ref'/('lift.dll' if sys.platform=='win32' else 'lift.so')))
 bound(lib.lift,[ct.c_int,ct.c_int,I,I,ct.c_int,I,I,ct.c_int])
 out=np.zeros((len(M),Z.shape[1]),np.int32)
 lib.lift(166,len(S),S,Z,len(M),M,out,Z.shape[1])
 return out.astype(np.int64)

def raise25(B,X):
 out=set()
 for b in B:
  for j,x in enumerate(b):
   if x<25 and (j+1==len(b)or b[j+1]>x+1):out.add(b[:j]+(x+1,)+b[j+1:])
 C=sorted(out);idx={b:i for i,b in enumerate(C)}
 Z=np.zeros((len(C),X.shape[1]),np.int32)
 for b,w in zip(B,X):
  v=w.astype(np.int32)
  for j,x in enumerate(b):
   if x<25 and (j+1==len(b)or b[j+1]>x+1):Z[idx[b[:j]+(x+1,)+b[j+1:]]]+=(25-x)*v
 return C,(Z%P).astype(np.uint16)

def combine(B,X,C,Y):
 I={b:i for i,b in enumerate(B)}
 D=B+[b for b in C if b not in I]; W=np.zeros((len(D),X.shape[1]),np.int32)
 W[:len(B)]=X
 idx={b:i for i,b in enumerate(D)}
 W[[idx[c]for c in C]]+=Y
 return D,(W%P).astype(np.uint16)

def direct_cap(B,X,K):
 # True v supported in cap 25. Express it using the auxiliary parameters of C_12,140.
 I=np.array([b[-1]<=25 for b in B])
 Z=rightnull(dchunk(X[~I],K,np.int32))
 C=[b for b in B if b[-1]<=25]
 V=dchunk(X[I],mm(K,Z),np.uint16)
 return I,C,Z,V

def test166():
 B,X,K,U=assemble(140,27)
 I,C,Z,V=direct_cap(B,X,K)
 assert Z.shape==(127,115)
 # At least 12 independent high-slot restrictions on D^0, which has 55 dimensions.
 F=np.load(here/'ref'/'v140.npz')
 A=F['X'][F['B'][:,-1]>=26,:55]
 assert A.shape[1]-rightnull(A).shape[1]==12
 del A,F,B,X
 M=probe(140,1100)
 J=obstruction(140,C,V,M)
 A=lifted_D(M)
 r=[rk(J),rk(A),rk(np.column_stack([A,J]))]
 print('13/166 obstruction',len(M),'rows, ranks',r,flush=True)
 assert r==[108,40,112]
 assert A.shape[1]+J.shape[1]-112-43==30

def pre167():
 B,X,K,U=assemble(140,27)
 Q=initial(140,27)
 assert Q.shape==(141,71)
 I=np.array([b[-1]<=25 for b in B])
 assert not np.any(mm(X[~I],Q))
 C=[b for b in B if b[-1]<=25]
 V=dchunk(X[I],Q,np.uint16)
 del X,B
 B1,U1=raise25(C,V)
 M=probe(141,1250)
 G=obstruction(141,B1,U1,M)
 B2,V2=candidate(141)
 assert V2.shape[1]==164
 H=obstruction(141,B2,V2,M)
 E=null(np.column_stack((H,G)))
 r=[rk(H),rk(G),164+71-E.shape[1]]
 print('13/167 obstruction',len(M),'rows, ranks',r,flush=True)
 assert r==[164,71,199] and E.shape==(235,36)
 v=dchunk(V,E[-71:],np.uint16)
 D,w=combine(B1,dchunk(U1,E[-71:],np.uint16),B2,dchunk(V2,E[:164],np.uint16))
 # w=u_26, u_27=-20 v/27. Store all Slater rows with last exponent 26 or 27.
 # In the total derivative, at the output exponent 26 the two contributions must cancel.
 idx={b:i for i,b in enumerate(C)}
 Z=np.zeros(v.shape,np.int32);spill=defaultdict(lambda:np.zeros(v.shape[1],np.int32))
 for j,b in enumerate(D):
  for i,a in enumerate(b):
   if not a or (i and b[i-1]+1==a):continue
   a0=b[:i]+(a-1,)+b[i+1:]
   if a0 in idx:Z[idx[a0]]+=a*w[j].astype(np.int32)
   else:spill[a0]+=a*w[j].astype(np.int32)
 assert all(not np.any(z%P)for z in spill.values())
 assert not np.any((Z.astype('int64')-20*v.astype('int64'))%P)
 top=np.vstack([w,v.astype(np.int64)*(-20*pow(27,-1,P)%P)%P]).astype(np.uint16)
 labels=[b+(26,)for b in D]+[b+(27,)for b in C]
 return labels,top

