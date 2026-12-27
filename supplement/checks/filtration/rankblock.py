"""Streaming elimination mod a prime <=251. 24-bit integers are represented exactly
by float32. The only BLAS products have at most 160 inner terms, so all products,
partial sums and residuals stay in this exact range. The pivot routine normalizes
each nonzero pivot by integral modular arithmetic."""
import ctypes as ct
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
from spin import *
from time import monotonic
rlib=ct.CDLL(str(Path(__file__).parent/'rank.dll'))
fp=np.ctypeslib.ndpointer(dtype=np.float32,flags='C_CONTIGUOUS')
ip=np.ctypeslib.ndpointer(dtype=np.int32,flags='C_CONTIGUOUS')
rlib.pivot.argtypes=[fp,ip,ip,ct.c_int,ct.c_int,ct.c_int]
rlib.pivot.restype=ct.c_int
rlib.subtract.argtypes=[fp,fp,ct.c_int,ct.c_int]
rlib.subtract.restype=None
class Stream:
    def __init__(self,N,q=251,B=128):
        assert (B+1)*q*q<2**24 and 0<q<=251
        self.N=N;self.q=q;self.B=B
        self.base=[];self.rank=0;self.processed=0;self.ids=[];self.pivots=[]
    def apply(self,A):
        R=np.ascontiguousarray(A%self.q,np.float32)
        for J,U in self.base:
            if not len(R) or not R.shape[1]:break
            Y=R[:,J]@U
            rlib.subtract(R,Y,R.size,self.q)
        return R
    def add(self,A):
        r=self.rank
        for t in range(0,len(A),self.B):
            S=A[t:t+self.B];b=len(S)
            if self.rank==self.N:
                self.processed+=b;continue
            R=self.apply(S)
            J=np.empty(b,np.int32);H=J.copy()
            z=rlib.pivot(R,J,H,b,self.N,self.q)
            if z:
                self.ids.extend(map(int,H[:z]+self.processed))
                self.base.append((J[:z].copy(),R[:z].copy()))
                self.pivots.extend(map(int,J[:z]))
                self.rank+=z
            self.processed+=b
        return self.rank-r
    def adds(self,A):
        return (self.apply(A)!=0).any(axis=1).astype(int).tolist()
if __name__=='__main__':
    for P in (251,197):
        for N,M,d in [(130,200,115),(370,464,347),(425,260,210),(708,819,521)]:
            rng=np.random.default_rng(87)
            A=rng.integers(P,size=(M,d))@rng.integers(P,size=(d,N))%P
            t=monotonic()
            s=Stream(N,P)
            n=s.add(A)
            u=monotonic()
            assert matrix(A,P).rank()==matrix(A[s.ids],P).rank()==matrix(A[s.ids][:,s.pivots],P).rank()==s.rank==n
            assert not s.apply(A).any()
            print(N,M,s.rank,'stream',round(u-t,3),'check',round(monotonic()-u,3),flush=True)
