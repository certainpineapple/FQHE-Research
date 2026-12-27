import sys

from dec import *
from flint import nmod_mat
def quickker(M):
 K=np.eye(M.shape[1],dtype=np.int64)
 for i in range(0,len(M),4096):
  R=mm(M[i:i+4096]%P,K)
  if R.any():K=mm(K,kn(R))
  if not K.shape[1]:break
 return K
def kn(M):
 A,r=nmod_mat((np.array(M)%P).tolist(),P).nullspace()
 return np.array([[int(A[i,j])for j in range(r)]for i in range(A.nrows())],np.int64)
def check(t):
 U={};R=[]
 for p in range(26,t-136):
  l=t-p
  L=np.load('v'+str(l)+'.npz')
  B=L['B']
  if p==26:X=L['X']
  else:
   r,c,a=np.load('d'+str(l+1)+'.npy')
   Y=np.zeros((len(B),X.shape[1]),np.int64)
   for h in range(0,len(r),50000):
    sl=slice(h,h+50000)
    np.add.at(Y,r[sl],X[c[sl]]*a[sl,None])
   X=Y%P*(-pow(p,-1,P))%P
  R.extend(X[(B==p).any(1)])
  U[p]=B,X
  for q in range(26,p):
   C,Y=U[q]
   I=np.flatnonzero((C==p).any(1))
   J=np.flatnonzero((B==q).any(1))
   A={tuple(z for z in C[i] if z!=p):Y[i]*(-1)**int(sum(C[i]>p)) for i in I}
   for i in J:R.append(A.pop(tuple(z for z in B[i] if z!=q),0)+X[i]*(-1)**int(sum(B[i]>q)))
   R.extend(A.values())
 K=kn(R) if len(R) else np.eye(X.shape[1],dtype=np.int64)
 print(t,'alt',K.shape,flush=True)
 np.save('U'+str(t),K)
if __name__=='__main__':
 for t in range(163,167):check(t)
