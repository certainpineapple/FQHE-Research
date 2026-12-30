"""Uniform inverse transfer and upper-degree tests; no extrapolation from samples."""
from bounds import *
def gamma(k,e,shift=0):
    b=4*(k-3)
    A=tripleop(k,e,b,shift)
    if e:
        E=fmpz_mat([[4*emul(T,1).get(v,0) for T in inputs(k-3,0)] for v in inputs(k-3,1)])
        A+=E*tripleop(k,e,b+1,shift)
    return A
def lift():
    for k in (11,12):
        for e in (0,1):
            assert len(fp(k,e,2))==len(inputs(k,e))
    assert len(fp(9,0,1))==1
    for e in (0,1):
        with redirect_stdout(StringIO()):
            A=cap(9,e,0,1,8)
        print('N=9 physical cap',e,rk(A))
        assert rk(A)==(1,8)[e]
    for k in (14,15):
        for e in (0,1):
            r=len(inputs(k,e))
            d=int(gamma(k,e).det())
            # determinant signed with frozen positions. degree <=3r.
            assert d and all(gamma(k,e,a).det()==d for a in range(1,3*r+1))
            for a in (1,2):
                assert gamma(k+3*a,e)==(-1)**a*gamma(k,e,a)
            print('Gamma',k,e,r,'degree <=',3*r,'constant',d)
    for a in range(17):
        n=4+a
        A=operator(12,1,13,a)
        B=fmpz_mat([s[:8] for s in A.tolist()[:8]])
        assert 2*B.det()==(3*n-2)*(27*n**3-27*n**2+24*n-8)
        assert operator(12,0,13,a)[2,0]==-1
        if a<=2:assert operator(3*n,1,4*n-3)==(-1)**a*A
    print('physical cap N>=12: degree <=16; 8x8 minor verified')
if __name__=='__main__':lift()
