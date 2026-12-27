from test import *
import ctypes as ct
D=ct.CDLL('./lift.dll')
T=np.ctypeslib.ndpointer(np.int32,flags='C_CONTIGUOUS')
D.lift.argtypes=[ct.c_int,ct.c_int,T,T,ct.c_int,T,T,ct.c_int]
def masks(t):
 def gen(i,r,b,m):
  if not i:
   if not r:yield b
   return
  for p in range(max(i-1,(r+comb(i,2)+i-1)//i),min(m,r-comb(i-1,2)+1)):
   yield from gen(i-1,r-p,b+(1<<p),p)
 return np.array(list(gen(13,t,0,26)),np.int32)
for t in range(163,167):
 L=np.load('v'+str(t-26)+'.npz');I=L['B'][:,-1]<25
 S0=np.array((1<<L['B'][I]).sum(1)+(1<<25),np.int32)
 X=mm(L['X'][I],np.load('U'+str(t)+'.npy')).astype(np.int32)
 a=masks(t-1);b=masks(t)
 T0=np.r_[a,-b];Y=np.zeros((len(T0),X.shape[1]),np.int32)
 D.lift(t,len(X),S0,X,len(Y),T0,Y,X.shape[1])
 K=kn(Y[:len(a)])
 B=np.array([[i for i in range(26) if u>>i&1] for u in b.tolist()])
 Y=mm(Y[len(a):],K)*26%P
 I=(B.cumsum(1)<np.array(S[1:]+[t])).any(1)
 J=kn(Y[I]);print(t,K.shape,J.shape,flush=True)
 np.savez('F'+str(t),B=B,X=mm(Y,J),K=mm(np.load('U'+str(t)+'.npy'),mm(K,J)))

 assert J.shape[1]==[1,3,9,30][t-163]
