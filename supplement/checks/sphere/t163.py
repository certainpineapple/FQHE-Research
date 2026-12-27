from test import *
t=163
L=np.load('F163.npz')
A=np.load('v137.npz')
B=np.r_[L['B'],np.column_stack([A['B'],np.full(len(A['B']),26)])]
X=np.r_[L['X'],mm(A['X'],L['K'])]
print(B.shape,X.shape,X.max())
U=defaultdict(int)
for b,x in zip(B.tolist(),X[:,0].tolist()):
 for j,i in enumerate(b):
  if i and (not j or b[j-1]<i-1):U[tuple(b[:j]+[i-1]+b[j+1:])]+=i*x
print('derivative',sum(x%P!=0 for x in U.values()))
for h in [(9,74),(7,39),(6,26),(8,54)]:
 print(h,local_tests(list(map(tuple,B.tolist())),26,X,[h]).shape)

assert local_tests(list(map(tuple,B.tolist())),26,X,[(9,74)]).shape[1]==0
