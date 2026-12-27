from mixed import *
A=np.load("high9.npz")
C=np.load("low9.npz")
K=np.load("klow9.npy")
B=np.vstack([A["B"],C["B"]]);X=mm(np.vstack([A["X"],C["X"]]),K)
I=X.any(1);B=B[I];X=X[I]
K=kn(X[B[:,4]>16])
print('cap',K.shape)
D=dict(zip(map(tuple,B[B[:,4]<=16].tolist()),mm(X[B[:,4]<=16],K)))
T=[]
for n in range(1,2):
 R=defaultdict(int)
 for b,x in D.items():
  for i,z in enumerate(b):
   cap=16 if i<5 else 9
   if z==cap or (i<4 and b[i+1]==z+1) or (5<=i<7 and b[i+1]==z):continue
   l=(cap-z)*(1 if i<5 else 1+b[5:].count(z+1))
   R[b[:i]+(z+1,)+b[i+1:]]+=l*x
 D={b:x*(-pow(n,-1,P))%P for b,x in R.items()}
 T.append(D)
G=dict(zip(map(tuple,B[B[:,4]<=16].tolist()),mm(X[B[:,4]<=16],K)))
R=[]
for n in range(1,2):
 for b,x in T[n-1].items():
  if b[-1]>9-n:
   z=b[:5]+tuple(sorted(b[5:7]+(9-n,)))
   A=G if b[-1]==9 else T[8-b[-1]]
   R.append(x-A.get(z,0))
 K2=kn(R);print(n,len(R),K2.shape);assert K2.shape==(36,0)
