from test import *
import ctypes as ct
D=ct.CDLL('./six.dll')
T=np.ctypeslib.ndpointer(np.int32,flags='C_CONTIGUOUS')
D.lift.argtypes=[ct.c_int,ct.c_int,T,T,ct.c_int,T,T,ct.c_int]
D.lift.restype=None
from itertools import permutations
import cut5
L=np.load(sys.argv[1] if len(sys.argv)>1 else 'left8.npz');Z=defaultdict(int)
V=mm(L['X'],cut5.cut(L['B'],L['X']))
for b,x in zip(L['B'].tolist(),V):
 mult=len(set(permutations(b[5:])))
 for p in permutations(range(3)):
  y=[b[5+i]+v for i,v in enumerate(p)]
  if len(set(y))<3:continue
  q=(-1)**(sum(i>j for i,j in combinations(y,2))+sum(i>j for i,j in combinations(p,2)))
  Z[tuple(b[:5]+sorted(y))]+=x*q*mult
B=np.array(list(Z)); X=np.array(list(Z.values()))%P
assert B[:,4].max()<=16 and B[:,7].max()<=13
highX=X.copy()
for i in range(5):X[B[:,i]==16]=0
S0=np.array((1<<B[:,:5]).sum(1)+(1<<(B[:,5:]+17)).sum(1)+65536,np.int32)
Ylist=defaultdict(list)
for y in combinations(range(14),3):Ylist[sum(y)].append(y)
A=np.array([x+y for x in combinations(range(17),6) for y in Ylist[68-sum(x)]])
T0=-np.array((1<<A[:,:6]).sum(1)+(1<<(A[:,6:]+17)).sum(1),np.int32)
Y=np.zeros((len(A),X.shape[1]),np.int32)
print(B.shape,A.shape,flush=True)
D.lift(68,len(X),S0,(17*X%P).astype(np.int32),len(Y),T0,Y,X.shape[1])
Y=Y.astype('int64')
K=kn(Y[A[:,2]==2]);print('triple',K.shape,flush=True)
assert K.shape==(8,8)
V=np.vstack([Y,highX])
A=np.vstack([A,np.column_stack([B[:,:5],np.full(len(B),17),B[:,5:]])])
I=V.any(1)
np.savez('stage6',B=A[I],X=V[I])
