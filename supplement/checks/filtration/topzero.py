"""Check T3..T6 for the top D_n-hole generator q=0."""
from universal import *
def co(j):
    return [((0,3),j,2),((0,4),j,-2),((1,2),j,-1),((0,1),j+1,-3-j),((0,2),j+1,4+2*j)]
def test(k,j):
    V=defaultdict(int)
    for I,b,c in co(j):
        for (A,lam,r,w),v in fixed(k,I).items():
            V[A,lam,b+r-w-j]+=v*comb(b+r,r)*c
    return tidy(V)
def run():
    t=monotonic()
    for k in (3,4,5,6):
        C=test(k,11)
        print(k,len(C),list(C.items())[:2],'t',monotonic()-t,flush=True)
        if not C:
            for j in range(12,13+hval(k)-compact(k+1)):
                assert not test(k,j)
if __name__=='__main__':run()
