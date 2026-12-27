from dec import *
import verify10 as a
from flint import nmod_mat
def kn(M):
 A,r=nmod_mat(M.tolist(),P).nullspace()
 return np.array([[int(A[i,j])for j in range(r)]for i in range(A.nrows())],np.int64)
G=np.loadtxt('test_rows.csv',dtype=int,delimiter=',')
assert np.all(G.sum(1)==95) and np.all(np.diff(G)>0) and G.min()==0
Y0=a.columns(G);np.save('ycert',Y0)
K=np.loadtxt('d1095_null.csv',delimiter=',',dtype='int64').T
assert not np.any(Y0@K.astype(object)) and len(v.piv(K.T))==15
Y=(Y0%P).astype('int64')
I=v.piv(Y);J=v.piv(Y[I].T)
assert len(I)==246
W=Y[:,J]@v.inverse(Y[I][:,J])%P
C,Q=primary(11,113)
assert Q.shape[1]==3
for t in [114,115,116,117]:
 B,X=primary(11,t)
 n=t-95;A={b:i for i,b in enumerate(B)}
 z=np.zeros((len(G),X.shape[1]),np.int64)
 for j,b in enumerate(G):
  i=A.get(tuple(sorted(list(b)+[n])))
  if i!=None:z[j]=X[i]*(-1)**int(sum(b>n))
 X=mm(X,null((z-W@z[I])%P))
 print('after10',t,X.shape,flush=True)
 if t<=115:
  Q=np.column_stack([X,spread(C,Q,B,34)]);C=B
  if t==115:
   assert Q.shape[1]==42 and len(v.piv(Q))==42
   np.savez('v115',B=B,X=Q)
 if t==117:
  for h in [(6,26),(7,39),(8,56),(9,73)]:X=local_tests(B,t-91,X,[h])
 M=e2(B,X)
 Z=kn(M)
 print('ker',Z.shape,flush=True)
 if t<117:
  assert not Z.shape[1];continue
 V=mm(X,Z)
 C=np.array(B);print('max rank',len(v.piv(V[C[:,-1]>=23])),len(v.piv(V[C[:,:9].sum(1)<=74])),len(v.piv(dec(B,V,59))))
 assert not V[C[:,-1]>=23].any()
 assert not V[C[:,:9].sum(1)<74].any()
 assert len(v.piv(V[C[:,:9].sum(1)==74]))==V.shape[1]
 assert len(v.piv(dec(B,V,59)))==V.shape[1]

