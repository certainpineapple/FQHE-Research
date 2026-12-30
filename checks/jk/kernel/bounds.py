"""Order tests on the first nonzero homogeneous term."""
from fuse import *
from contextlib import redirect_stdout
from io import StringIO
def cap(l,e,j,q,b):
    t=deg(l)+e
    return [x for i in range(b+1,t-max(0,deg(l-q))+1) for x in rows(l,e,j,i,q)]
def rk(A):
    return 0 if not A else nmod_mat(fmpz_mat(A),P).rank()
def test(k,j,d,extra=True,alpha=None,gamma=None,pair=None,hw=False):
    l=k+3*j
    t=d+4*k*j+6*j*(j-1)
    e=t-deg(l)
    assert e==d-deg(k)
    with redirect_stdout(StringIO()):
        if j>=2 and k<=5:
            r=len(fp(l,e,j))
        else:
            r=len(probes(l,e))
        M=[]
        if extra:
            M+=fp(l,e,j+1)
        ranks=[rk(M)]
        if hw:
            M+=rows(l,e,j,'D')
            ranks.append(rk(M))
        for q,b in [(1,alpha),(3,gamma)]:
            if b is not None:
                M+=cap(l,e,j,q,b+(4*j if q==1 else 4*(l-3)))
                ranks.append(rk(M))
        if pair is not None:
            for a in range(pair//2+4*j+1,t-deg(l-1)+1):
                W=cap(l-1,t-a-deg(l-1),j,1,pair+8*j-a)
                if W:M+=(fmpz_mat(W)*operator(l,e,a)).tolist()
            ranks.append(rk(M))
    good=ranks[-1]==r
    print('order',k,j,d,'l,e',l,e,'upper',r,'ranks',ranks,'OK' if good else 'gap '+str(r-ranks[-1]),flush=True)
    return good
def check():
    ok=True
    for k,j,a in [(6,0,14),(7,0,21),(8,0,30),(9,0,40),(6,1,12),(7,1,19),(8,1,28),(9,1,38),(7,2,19),(8,2,27)]:
        for d in range(deg(k),a):ok&=test(k,j,d)
    for k,b in [(2,0),(3,1),(4,4),(5,8),(6,13),(7,20)]:
        for d in range(deg(k),b):ok&=test(k,2,d,k==7,gamma=-1)
    for k,j,d,a,g in [(10,1,48,10,-2),(8,2,27,8,-1),(6,2,13,5,-1),(5,2,8,4,-1),(7,2,20,6,-1),(8,1,29,8,-1),(8,2,28,8,-1),(8,2,29,8,-1),(9,1,39,9,-1)]:
        ok&=test(k,j,d,alpha=a,gamma=g,hw=True)
    ok&=test(8,1,28,alpha=8,pair=15,hw=True)
    ok&=test(9,1,38,alpha=9,hw=True)
    assert ok
if __name__=='__main__':
    assert __debug__
    check()
