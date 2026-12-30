"""Nine-body JK only: bounds for polynomials zero on each triple."""
from res_space import *

def check():
    for k,tmin in ((6,14),(7,21),(8,30),(9,40)):
        for t in range(deg(k),tmin):
            assert test(k,0,t)
    assert test(8,0,30,alpha=8,pair=15,hw=True)
    L=leaf(9,0,5,True)
    assert L.dim==1
    say('9,40 HW candidates with E1=0',L.dim)
    for t in (50,51):
        h=Parent(10,0,t-46,True,t-40,0,1,0,leaf,goal=0)
        assert h.dim==0
        # Independent evaluation of the first moment (simple poles).
        X=points(10,0,0)
        m=t-41
        vals=[]
        for x in X:
            R=[v-x for v in X if v!=x]
            vals.append(prod(pow(v,m,P) for v in R)%P
                       *int((fastrow(9,5,tuple(inv(v) for v in R))@L.maps[0]%P)[0]))
        val=sum(vals)%P
        assert val and val==int(h.at(X,1)[0,0])
        say('10',t,'E1=0 moment on the one column',val)

    J=leaf(9,0,6,True)
    assert J.dim==4
    say('9,41 HW candidates with E1=0',J.dim)
    A=Parent(10,0,6,True,12,0,2,0,leaf,goal=0)
    assert A.dim==4
    def child(k,j,e,g):
        assert (k,j,e,g)==(10,0,6,True)
        return A
    B=Parent(11,0,6,True,12,0,1,0,child,goal=0)
    assert not B.dim
    say('11,64 HW bound',B.dim,'using nine-body M=77')
    for a,b in [(11,17),(12,19)]:
        n=20;K=3*n-a;D=4*n-b
        assert 9*D+28-12*K==(7 if a==11 else 1)
        assert 2*K-8-D>2*(9*D+28-12*K)
        assert 7*D+21-9*K<2*K-7-D
        assert 6*D+20-8*K==(6 if a==11 else 2)
        n=12;K=3*n-a;D=4*n-b
        assert 5*D+19-7*K<0
        assert 4*D+18-6*K<0
        assert 4*D+16-5*K<=n+3
        assert 2*K-D-2==2*n-7
        assert 2*D+6-2*K-(a==11)==(2*n-7 if a==11 else 2*n-8)
        say('intercepts in the outside degree checks K,D offsets',a,b,'OK')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    check()
