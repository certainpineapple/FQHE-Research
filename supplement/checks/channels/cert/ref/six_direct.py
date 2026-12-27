"""Check every low derivative row, and form Delta(y) by ordinary multiplication."""
from test import *
from itertools import permutations
import ctypes as ct
import sys
lib=ct.CDLL('./six.dll')
T=np.ctypeslib.ndpointer(np.int32,flags='C_CONTIGUOUS')
lib.lift.argtypes=[ct.c_int,ct.c_int,T,T,ct.c_int,T,T,ct.c_int]
lib.lift.restype=None
L=np.load(sys.argv[1] if len(sys.argv)>1 else 'left8.npz')
B,V=L['B'],L['X'].astype(np.int64)
assert len(V)==len(set(map(tuple,B.tolist()))) and V.shape[1]==27
assert B[:,4].max()<=16 and B[:,7].max()<=10
sgn={p:(-1)**sum(i>j for i,j in combinations(p,2)) for p in permutations(range(3))}
raw=defaultdict(int)
for b,x in zip(B.tolist(),V):
 for u,v0,w in set(permutations(b[5:])):
  for (a,c,d),s in sgn.items():
   if u+a<v0+c<w+d:
    raw[tuple(b[:5])+(u+a,v0+c,w+d)]+=x*s
raw={b:x%P for b,x in raw.items() if (x%P).any()}
# No sorting of output monomials, no orbit factors.
print('convolution',len(raw),flush=True)
def rows(k,cap,total):
 y=defaultdict(list)
 for a in combinations(range(14),3):y[sum(a)].append(a)
 return [x+z for x in combinations(range(cap+1),k) for z in y[total-sum(x)]]
def code(b):
 return sum(1<<i for i in b[:-3])+sum(1<<(17+i) for i in b[-3:])
src={b[:5]+(16,)+b[5:]:17*x%P for b,x in raw.items() if b[4]<16}
dst=rows(6,16,68)
I=np.array(list(map(code,src)),np.int32)
J=-np.array(list(map(code,dst)),np.int32)
X=np.array(list(src.values()),np.int32)
Y=np.zeros((len(dst),27),np.int32)
lib.lift(68,len(I),I,X,len(J),J,Y,27)
Y=Y.astype(np.int64)
# Verify D(A+Z)=0 on every monomial, including x_6^17. A is the high part.
eqs=defaultdict(int)
def accumulate_der(b,x):
 for i,a in enumerate(b):
  if a and (i==0 or i==6 or b[i-1]+1<a):
   eqs[b[:i]+(a-1,)+b[i+1:]]+=a*x
for b,x in raw.items():accumulate_der(b[:5]+(17,)+b[5:],x)
for b,x in zip(dst,Y):accumulate_der(b,x)
assert all(not (x%P).any() for x in eqs.values())
print('all derivative equations checked',len(eqs),flush=True)
Yall=np.vstack([Y,np.array(list(raw.values()))])
Ball=np.array(dst+[b[:5]+(17,)+b[5:] for b in raw])
assert Yall.shape[1]==27 and np.all(Ball.sum(1)==68)
np.savez('six27',B=Ball,X=Yall)
