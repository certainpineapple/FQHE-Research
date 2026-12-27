"""Second test of the lifting obstruction in electronic degrees 167,168."""
from test import *
import ctypes as ct
import sys
lib=ct.CDLL('./cross.dll')
T=np.ctypeslib.ndpointer(np.int32,flags='C_CONTIGUOUS')
Q=np.ctypeslib.ndpointer(np.uint16,flags='C_CONTIGUOUS')
lib.cross.argtypes=[ct.c_int,ct.c_int,T,Q,ct.c_int,ct.c_int,T,T,ct.c_int]
def randomrows(t,n):
 g=np.random.default_rng(344+t)
 out=set()
 while len(out)<n:
  b=np.argpartition(g.random((6000,26)),12,axis=1)[:,:13]
  I=b.sum(1)==t+25
  out.update((1<<b[I]).sum(1).tolist())
 a=np.array(sorted(out),np.int32)
 assert all(m.bit_count()==13 and sum(i for i in range(26) if m>>i&1)==t+25 for m in a.tolist())
 return a
from fractions import Fraction
from math import prod
def coef(r,s):
 return sum(Fraction(comb(j+s,s)*comb(r-s,j),comb(25,j)) for j in range(r-s+1))
f=(coef(16,0)/coef(18,1)-1)/18
factor=f.numerator*pow(f.denominator,-1,P)%P
print('coefficient',f,flush=True)
for t,file in zip((141,142),sys.argv[1:] or ('left141.npz','u26.npz'),strict=True):
 L=np.load(file);X=L['X'].astype(np.uint16);A=(1<<L['B']).sum(1).astype(np.int32)
 S=randomrows(t,3200);Y=np.zeros((len(S),X.shape[1]),np.int32)
 lib.cross(t,len(X),A,X,X.shape[1],len(S),S,Y,factor)
 K=kn(Y);print(t,K.shape,flush=True);assert K.shape[1]==0
