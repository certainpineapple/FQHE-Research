from top import *
def e2mat(B,X):
 pos=defaultdict(lambda:np.zeros(X.shape[1],np.int64))
 B=np.array(B)
 for b,x in zip(B[B[:,2]==2].tolist(),X[B[:,2]==2].astype(np.int64)):
  for i,j,k in combinations(range(3,len(b)),3):
   a,c,d=b[i],b[j],b[k]
   u=tuple(b[3:i]+b[i+1:j]+b[j+1:k]+b[k+1:])
   if u[0]<5:continue
   pos[u]+=x*((c-a)*(d-c)*(d-a)*(-1)**(i+j+k))
 return {tuple(z-5 for z in b):x%P for b,x in pos.items()}
def mont(F,n):
 for _ in range(n):
  R=defaultdict(int)
  for b,x in F.items():
   m=len(b)
   for j in range(m+1):
    for I in combinations(range(m),j):
     z=list(b)
     for i in I:z[i]+=1
     if all(a<c for a,c in zip(z,z[1:])):R[tuple(z)]+=x*(-1)**j
  F={b:x%P for b,x in R.items() if (x%P).any()}
 return F
def cut(B,X):
 L=np.load('v115.npz')
 T=e2mat(L['B'],L['X'])
 assert len(v.piv(np.array(list(T.values()))))==42
 F=defaultdict(int)
 for b,x in zip(B.tolist(),X):
  if b[5]==0 and b[7]==10:F[tuple(b[:5])]+=x
 K=impose(mont(F,5),T)
 print('five plus two:',K.shape,flush=True)
 assert K.shape==(27,8)
 return K
if __name__=='__main__':
 L=np.load('left8.npz')
 np.save('cut5',cut(L['B'],L['X']))
