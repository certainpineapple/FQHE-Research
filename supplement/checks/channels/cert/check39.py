"""Check the restricted slot (23,26) of the six-electron comparison.
The left side is evaluated in two independent ways.
"""
from fuse import *
@lru_cache(None)
def minor(a,c):
 if not a:return 1
 if a[0]>c[0] or a[-1]+5<c[-1]:return 0
 v=0
 for i,x in enumerate(a):
  if x>c[0]:break
  d=c[0]-x
  if d<=5:v+=(-1)**(i+d)*comb(5,d)*minor(a[:i]+a[i+1:],c[1:])
 return v
def columns():
 B,X=geth(10,92,21,gets())
 C,Y=geth(10,91,20,gets())
 assert X.shape[1]==9 and Y.shape[1]==3
 # Lift through the full rank of the proper conditions in these two degrees.
 Z=np.column_stack((lookupraise(C,Y,B),X))
 U=defaultdict(lambda:np.zeros(12,np.int64))
 for b,x in zip(B,Z):
  if b[2]!=2:continue
  b=b[3:];x=x.astype(np.int64)
  for i,j,k in combinations(range(7),3):
   a,c,d=b[i],b[j],b[k]
   u=b[:i]+b[i+1:j]+b[j+1:k]+b[k+1:]
   U[u]+=x*((c-a)*(d-a)*(d-c)*(-1)**(i+j+k))
 return {b:x%P for b,x in U.items()}
def verify(path=here/'ref'):
 H=columns()
 X={tuple(j+5 for j in a[:-2]):v for a,v in sixcols(path).items() if a[-2:]==(18,21)}
 ii=sorted(set(H)|set(X))
 z1=np.zeros(12,np.int64);z2=np.zeros(27,np.int64)
 A=np.array([np.r_[H.get(a,z1),X.get(a,z2)]for a in ii],np.int64)
 print('full matrix',A.shape,'ranks',rk(A[:,:12]),rk(A[:,12:]),rk(A),flush=True)
 J=rrows(A);S=[ii[i] for i in J]
 assert len(J)==39
 B=np.load(path/'six27.npz')
 terms=[(tuple(b[:6]),x.astype(np.int64))for b,x in zip(B['B'].tolist(),B['X'])if b[6]==0 and b[8]==13]
 print(len(terms),'input terms,',len(J),'selected rows',flush=True)
 for j,b in zip(J,S):
  c=tuple(i-5 for i in b)+(18,21)
  row=np.zeros(27,np.int64)
  for a,x in terms:
   if all(0<=i-h<=5 for h,i in zip(a,c)):row+=minor(a,c)*x
  assert np.array_equal(row%P,A[j,-27:])
 det=int(nmod_mat(A[J].tolist(),P).det())
 assert det
 np.savetxt(here/'slot39.csv',np.column_stack([np.array(S),A[J]]),fmt='%d',delimiter=',')
 print('PASS: joint 39 by 39 determinant mod',P,'is',det,flush=True)
if __name__=='__main__':verify()
