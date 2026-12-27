exec(open('t167.py').read().split('t=167')[0])
t=168
L=np.load('u26.npz')
B=L['B'];I=B[:,-1]<25
S0=np.array((1<<B[I]).sum(1)+(1<<25),np.int32)
X=L['X'][I].astype(np.int32)
a=masks(t-1);b=masks(t)
T0=np.r_[a,-b];Y=np.zeros((len(T0),X.shape[1]),np.int32)
print(len(X),X.shape,len(a),flush=True)
D.lift(t,len(X),S0,X,len(Y),T0,Y,X.shape[1])
K=kn(Y[:len(a)])
print('after',K.shape,flush=True)
if not K.shape[1]:quit()
V=mm(Y[len(a):],K)*26%P
W=mm(L['X'].astype(np.int64),K)
J=np.load('../proof18/left141.npz')['B']
idx={b:i for i,b in enumerate(map(tuple,J.tolist()))}
Z=np.zeros((len(J),K.shape[1]),np.int64)
def drop(b):
 for i,x in enumerate(b):
  if x and (not i or b[i-1]<x-1):yield b[:i]+(x-1,)+b[i+1:],x
for u,x in zip(map(tuple,B.tolist()),W):
 for k,r in drop(u):
  if k in idx:Z[idx[k]]+=r*x
Z=Z%P*(-pow(27,-1,P))%P
A=np.r_[b,(1<<B).sum(1)+(1<<26),(1<<J).sum(1)+(1<<27)]
X=np.vstack([V,W,Z])
A=A.astype(np.int32)
assert ((A>>26)!=3).all()
I=np.any(X,1)
np.savez('w168',A=A[I],X=X[I].astype(np.uint16))
print('w168',X[I].shape)
