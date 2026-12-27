from test import *
import ctypes as ct
lib=ct.CDLL('./cg.dll')
T=np.ctypeslib.ndpointer(np.int32,flags='C_CONTIGUOUS')
Q=np.ctypeslib.ndpointer(np.uint16,flags='C_CONTIGUOUS')
lib.cg.argtypes=[ct.c_int,ct.c_int,T,Q,ct.c_int,ct.c_int,T,T]
def randomrows(F,n):
 # fixed sample of 14-subsets in degree F+168
 g=np.random.default_rng(239+F)
 out=set()
 while len(out)<n:
  b=np.argpartition(g.random((5000,F+1)),13,axis=1)[:,:14]
  I=b.sum(1)==F+168
  out.update((1<<b[I]).sum(1).tolist())
 a=np.array(sorted(out),dtype=np.int32)
 assert all(m.bit_count()==14 and sum(i for i in range(F+1) if m>>i&1)==F+168 for m in a.tolist())
 return a
if __name__=='__main__':
 L=np.load('w168.npz');X=L['X'];A=L['A']
 for F in (27,28):
  B=randomrows(F,4096);Y=np.zeros((len(B),X.shape[1]),np.int32)
  lib.cg(F,len(X),A,X,X.shape[1],len(B),B,Y)
  K=kn(Y);print(F,K.shape,flush=True)
  np.save('k'+str(F),K)
