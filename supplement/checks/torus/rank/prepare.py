from dec import *
import verify10 as a
from flint import nmod_mat
def kn(M):
 A,r=nmod_mat(M.tolist(),P).nullspace()
 return np.array([[int(A[i,j])for j in range(r)]for i in range(A.nrows())],np.int64)
G=np.loadtxt('test_rows.csv',dtype=int,delimiter=',')
assert np.all(G.sum(1)==95) and np.all(np.diff(G)>0) and G.min()==0
Y0=np.load('ycert.npy',allow_pickle=True)
K=np.loadtxt('d1095_null.csv',delimiter=',',dtype='int64').T
assert not np.any(Y0@K.astype(object)) and len(v.piv(K.T))==15
Y=(Y0%P).astype('int64')
I=v.piv(Y);J=v.piv(Y[I].T)
assert len(I)==246
W=Y[:,J]@v.inverse(Y[I][:,J])%P
B,X=primary(12,140)
X=local_tests(B,27,X,[(6,26),(7,39),(8,56),(8,55),(8,54),(9,73),(9,72),(9,71)])
print('primary12',X.shape,flush=True)
D={b:i for i,b in enumerate(B)}
for p in range(26,17,-1):
 q=45-p
 if q>27 or p>=q:continue
 z=np.zeros((len(G),X.shape[1]),np.int64)
 for j,b in enumerate(G):
  i=D.get(tuple(sorted(list(b)+[p,q])))
  if i!=None:z[j]=X[i]*(-1)**int(sum(b>p)+sum(b>q))
 X=mm(X,null((z-W@z[I])%P))
 print('after10',p,X.shape,flush=True)
data={}
for t in range(137,141):
 if t<140:C,Y=primary(12,t)
 else:C,Y=B,X
 if t>137:
  idx={b:i for i,b in enumerate(data[t-1][0])}
  r=[];c=[];a=[]
  for i,b in enumerate(C):
   for u,z in enumerate(b):
    if z and (not u or b[u-1]+1<z):
     k=idx.get(b[:u]+(z-1,)+b[u+1:])
     if k!=None:r.append(k);c.append(i);a.append(z)
  H=np.array([r,c,a])
  J=np.zeros((len(C),data[t-1][1].shape[1]),np.int64);np.add.at(J,c,data[t-1][1][r])
  Y=np.column_stack([Y,J%P])
 else:H=None
 assert Y.shape[1]==[1,9,27,82][t-137] and len(v.piv(Y))==Y.shape[1]
 data[t]=(C,Y,H)
 print(t,Y.shape,flush=True)
 np.savez('v'+str(t),B=np.array(C),X=Y)
 if H is not None:np.save('d'+str(t),H)

