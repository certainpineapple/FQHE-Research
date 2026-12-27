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

for t,file in [(167,'left141.npz'),(168,'u26.npz')]:
 L=np.load(file)
 B=L['B'];I=B[:,-1]<25
 S0=np.array((1<<B[I]).sum(1)+(1<<25),np.int32)
 X=L['X'][I].astype(np.int32)
 T0=masks(t-1)
 Y=np.zeros((len(T0),X.shape[1]),np.int32)
 print(t,len(X),X.shape,len(T0),flush=True)
 D.lift(t,len(X),S0,X,len(Y),T0,Y,X.shape[1])
 K=quickker(Y)
 print(t,'after',K.shape,flush=True)
 assert K.shape[1]==0
