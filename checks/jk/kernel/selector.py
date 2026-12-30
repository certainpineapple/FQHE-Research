"""Upper certificates for the kernel of the n-2 triple restriction."""
from res_mixed import *

from itertools import combinations
import res_space as rs
@cache
def samples(k,j):
    Y=Random(1742).sample(range(1,P),j)
    pool=Random(8398).sample(range(1,P),k+4)
    assert not set(Y)&set(pool)
    # First a smaller pool then extend.
    return [tuple(R)+tuple(Y) for R in sorted(combinations(pool,k),key=lambda x:max(pool.index(a) for a in x))]
def grids(k,j,i):
    L=samples(k,j)
    return L[i] if i<len(L) else points(k,j,i)

class Core(Registry):
    def get(self,k,j,e,g):
        if k+3*j in (10,11,12) and e<=1:return leaf(k,j,e,g) if e>=0 else empty
        return super().get(k,j,e,g)

    def mk(self,case,F=(),G=(),n=14,gate=True,goal=0,name=''):
        k,j,d,a,b,x,y=case
        seen=[]
        def grab(u,v,e,g):
            if v==j:q=1;W=F;top=d-a+x-1-deg(k-1)
            else:q=3;W=G;top=d-b+y-1-deg(k)
            r=top-e
            assert r>=0
            if r<len(W):
                J=W[r]
                assert (J.k,J.j,J.e)==(u,v,e) and (g or not J.g)
                seen.append((q,r))
                return J
            return self.get(u,v,e,g)
        h=Parent(k,j,d-deg(k),gate,a,b,x,y,grab,n,goal,name)
        assert len(seen)==len(F)+len(G)
        if name.startswith('Z') or name=='10x':assert h.dim==0
        if name=='I7':assert h.dim==1
        return h
    def kernel(self):
        def group(name,case,F=(),G=(),n=10,gate=True):
            return self.mk(case,F,G,n,gate,0,name)
        self.group(7,1,True,6,-3,0,[(1,0),(2,0),(3,0),(4,0)],11)
        self.start[4,2,True]=-2
        self.data[4,2,2,True]=Mixed(2,True,one=True)
        self.group(8,1,True,7,-4,0,[(1,0),(2,0),(3,0),(3,0)],8)
        self.group(9,1,True,7,-5,2,[(1,0),(2,0)],8)
        assert self.act[7,1,True]>=2
        assert self.act[8,1,True]>=2
        assert self.act[9,1,True]>=3
        group('10x',(10,1,48,10,-2,1,0))
        S=group('S',(5,2,8,6,2,3,3),n=22)
        H=group('H',(6,2,13,7,1,3,2),(S,),n=10)
        self.group(7,2,True,6,-1,0,[(1,0)],6)
        I7=group('I7',(7,2,19,7,0,2,1),(H,),n=7)
        self.data[7,2,1,True]=I7
        group('Z19',(7,2,19,7,-1,2,1),(H,),n=10)
        self.group(8,2,True,7,-2,0,[(1,0)],8)
        assert self.act[7,2,True]>=0 and self.act[8,2,True]>=0
        group('Z27',(8,2,27,8,-1,1,1))
        group('Z13',(6,2,13,5,-1,1,0),(S,),n=17)
        A4=Mixed(2,True,4,0,one=True)
        group('Z8',(5,2,8,4,-1,1,0),(A4,),n=25)
        J=group('J',(7,1,21,8,0,3,0))
        B=group('B',(8,1,29,9,-1,2,0),(J,))
        T=group('T',(6,2,13,7,0,3,1),(S,),n=22)
        U=group('U',(7,2,20,7,0,1,2),(T,),(J,))
        group('Z28',(8,2,28,8,-1,1,1),(U,),(B,))
        G=group('G',(6,2,14,6,0,1,2),(S,),n=40)
        group('Z20',(7,2,20,6,-1,1,0),(G,))
        L=group('L',(7,1,21,7,0,2,0))
        group('Z29x',(8,1,29,8,-1,1,0),(L,))
        V=group('V',(7,2,21,7,0,1,1),(G,),(L,),n=37)
        group('Z29y',(8,2,29,8,-1,1,0),(V,),n=24)
        K=group('K',(7,1,22,8,1,2,0))
        C=group('C',(8,1,30,9,0,2,0),(K,L))
        group('Z39',(9,1,39,9,-1,1,0),(C,))
