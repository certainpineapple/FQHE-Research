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

def both():
 L=np.load('six27.npz')
 pos=defaultdict(int)
 for b,x in zip(L['B'].tolist(),L['X']):
  if b[6]==0 and b[8]==13:pos[tuple(b[:6])]+=x
 F=mont(pos,5)
 L=np.load('v141all.npz')
 T=e2mat(L['B'],L['X'])
 # Both column sets are evaluated on the same monomials. We keep all rows.
 assert len(v.piv(np.array(list(T.values()))))==65
 print('monomials',len(F),len(T),flush=True)
 return F,T
if __name__=='__main__':
 F,T=both()
 K=impose(F,T)
 print('six plus two: 65 target columns, remaining kernel',K.shape,flush=True)
 assert K.shape==(27,0)
