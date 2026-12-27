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
t=141;F=25
B=labels(12,F,t,S[:12]+[t])
d,X=solve(B,F,[(9,74),(6,26),(7,39),(8,56),(9,73)])
print(len(B),d,X.shape,flush=True)
D={b:i for i,b in enumerate(B)}
for p in range(22,20,-1):
 q=46-p
 z=np.zeros((len(G),X.shape[1]),np.int64)
 for j,b in enumerate(G):
  i=D.get(tuple(sorted(list(b)+[p,q])))
  if i!=None:z[j]=X[i]*(-1)**int(sum(b>p)+sum(b>q))
 X=mm(X,null((z-W@z[I])%P))
 print('after10',p,X.shape,flush=True)
R=dec(B,X,68);X=mm(X,kn(R))
print('after triple',X.shape,flush=True)
B=np.array(B)
R=defaultdict(lambda:np.zeros(X.shape[1],np.int64))
for b,x in zip(B.tolist(),X):
 if b[2]!=2:continue
 for i,j,k in combinations(range(3,12),3):
  a,c,d=b[i],b[j],b[k]
  u=tuple(b[3:i]+b[i+1:j]+b[j+1:k]+b[k+1:])
  R[u]+=x*((c-a)*(d-a)*(d-c)*(-1)**(i+j+k))
T=defaultdict(lambda:np.zeros(X.shape[1],np.int64))
for b,x in R.items():
 x=x%P
 for i,j,k in combinations(range(6),3):
  a,c,d=b[i],b[j],b[k]
  u=b[:i]+b[i+1:j]+b[j+1:k]+b[k+1:]+(a+c+d,)
  T[u]+=x*((c-a)*(d-a)*(d-c)*(-1)**(i+j+k))
M=np.array(list(T.values()))%P
K=kn(M)
print(K.shape)

X=mm(X,K)
assert X.shape[1]==53
np.savez('left141',B=B,X=X)
for p in (26,):
 R=defaultdict(lambda:np.zeros(X.shape[1],np.int64))
 for b,x in zip(B.tolist(),X):
  if sum(b[-2:])+p<73:continue
  for i,j in combinations(range(12),2):
   a,c=b[i],b[j]
   if a+c+p<73:continue
   u=tuple(b[:i]+b[i+1:j]+b[j+1:])
   R[u]+=x*((c-a)*(p-a)*(p-c)*(-1)**(i+j))
 print(p,len(v.piv(np.array(list(R.values()))%P)))

 assert len(v.piv(np.array(list(R.values()))%P))==53
