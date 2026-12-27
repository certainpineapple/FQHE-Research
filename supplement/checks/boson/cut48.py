"""Finite part of the simultaneous B(9,39) + B(10,48) proof.
Uses only the local cutoffs declared below.  In particular the ten-body
space is never assumed at degrees 49 and 50.
"""
from jets import s,image,block,cut,stack,center_top
from hermite_cert import dim,out,realspace
from coupled import Family
from verify import Checks,compare

class Short(Checks):
    def __init__(self):
        super().__init__(9,39,4)
        self.eps[10]=2
        self.K=10
        assert 2*48<=10*12
        assert [s(k)+self.eps[k] for k in range(4,11)]==[2,7,13,20,29,39,48]

    def group(self,label,case,n,Hx=(),Hy=(),gate=True):
        return Family(self,label,case,n,Hx,Hy,gate)

    def equal(self,label,case,n,Hx,gate=True):
        k,j,d,a,b,wx,wy=case
        e=d-s(k)
        self.need(k,j,e-1,gate)
        L=self.group(label,case,n,Hx,gate=gate)
        goal=dim(k,j,e,gate)-dim(k,j,e-1,gate)
        assert L.left==goal==realspace(k,j,d,a,b,gate).ncols()
        self.ext[k,j,gate]=e
        out('comparison through',k,j,e,int(gate),'invariant dimension',goal)
        return L

    def zero(self,label,case,n,Hx,Hy=()):
        L=self.group(label,case,n,Hx,Hy)
        assert L.left==0

    def base(self):
        # (5,2), (6,2) without an extra triple condition.
        self.extend(5,2,4,0,-1,[(1,1),(2,1),(3,2)],gate=False)
        self.extend(6,2,5,0,-1,[(2,1),(2,1)],gate=False)
        F=self.group('F',(5,2,8,6,2,3,3),18,gate=False)
        self.equal('I6',(6,2,12,6,1,3,2),10,(F,),gate=False)
        # One center with the extra triple condition.
        self.extend(8,1,7,-4,0,[(1,0),(2,0)])
        D=self.group('D',(7,1,21,9,0,4,0),8)
        self.equal('I8',(8,1,28,9,-2,3,0),6,(D,))
        E=self.group('E',(8,1,29,10,-1,3,0),10,(D,))
        self.extend(9,1,7,-5,2,[(1,0)])
        self.equal('I9',(9,1,38,10,-2,2,0),6,(E,))
        self.single(10,1,48,10,-2,1,0)
        # Two centers with the extra condition.
        S=self.group('S',(5,2,8,6,2,3,3),13)
        H=self.group('H',(6,2,13,7,1,3,2),14,(S,))
        self.extend(7,2,6,-1,0,[(1,0)])
        self.equal('I7',(7,2,19,7,0,2,0),8,(H,))
        self.extend(8,2,7,-2,0,[(1,0)])
        self.single(8,2,27,8,-1,1,1)
        self.single(5,2,8,4,-1,1,0)
        return S

    def low(self):
        for k,j,d in [(6,0,14),(7,0,21),(8,0,30),(9,0,40),
                      (6,1,12),(7,1,19),(8,1,28),(9,1,38)]:
            self.need(k,j,d-1-s(k))
            out('extra triple',k,j,d,[compare(k,j,e,image(k-3,j+1,e))
                                     for e in range(d-s(k))])
        for k,d in [(2,0),(3,1),(4,4),(5,8),(6,13),(7,20)]:
            self.need(k,2,d-1-s(k),k>=6)
            out('decay',k,d,[compare(k,2,e,center_top(k,2,e)) for e in range(d-s(k))])
        for k,e,prev in [(8,2,20),(9,3,29)]:
            self.need(k,1,e)
            b=prev-s(k-1)
            M=stack(image(k-3,2,e),*(block(k,1,e,1,u) for u in range(b)))
            if k==8:
                # alpha=8 for each x. The sum of two highest powers
                # cannot reach 16 since the six-particle bound is 13.
                z=28-16-s(6)
                assert z==1
                M=stack(M,block(7,1,b,1,z)*cut(11,e,1,b))
            out('caps',k,e,compare(k,1,e,M))

    def late(self,S):
        # q_6,2 = 13 with q_6,1 >= 14. Then a(5) >= 8.
        self.zero('Z13',(6,2,13,5,-1,1,0),9,(S,))
        # a = 20
        J=self.group('J',(7,1,21,8,0,3,0),8)
        B=self.group('B',(8,1,29,9,-1,2,0),10,(J,))
        T=self.group('T',(6,2,13,7,0,3,1),14,(S,))
        U=self.group('U',(7,2,20,7,0,1,2),16,(T,),(J,))
        self.zero('Z28',(8,2,28,8,-1,1,1),4,(U,),(B,))
        # a = 21
        G=self.group('G',(6,2,14,6,0,1,2),24,(S,))
        self.zero('Z20',(7,2,20,6,-1,1,0),9,(G,))
        L=self.group('L',(7,1,21,7,0,2,0),8)
        self.zero('Z29x',(8,1,29,8,-1,1,0),4,(L,))
        V=self.group('V',(7,2,21,7,0,1,1),33,(G,),(L,))
        self.zero('Z29y',(8,2,29,8,-1,1,0),8,(V,))
        K=self.group('K',(7,1,22,8,1,2,0),0)
        C=self.group('C',(8,1,30,9,0,2,0),13,(K,L))
        self.zero('Z39',(9,1,39,9,-1,1,0),4,(C,))

def verify():
    t=Short()
    S=t.base()
    t.low()
    t.late(S)
    out('All certificates for cutoffs 39 and 48 passed.')

if __name__=='__main__':
    verify()
