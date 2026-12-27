"""Integer arithmetic for the sharp disk-degree induction.
n is arbitrary. The only large-n checks are three affine progressions.
"""
from math import comb

def h(n):return (2*n*n-6*n-2)//3
def s(n):return h(n)+comb(n,2)
a=[0,0,0,0,2,7,13,20,29,39,50]
def margin(M,k,q,b):return (M-k)*(b+1-q)-h(M)+h(M-k)+1+q
def descent(n,k):return a[k]+(n-k)*(a[k+1]+1-a[k])+h(n-k)-h(n)
def local():
    for k,q,b in [(9,39,50),(8,29,39),(7,20,29),(6,13,20),(5,7,13),(4,2,7),
                  (6,14,21),(5,8,14),(4,3,8),(3,0,3),(1,-2,-1),(2,-1,1)]:
        for M in (10,11,12):
            val=margin(M,k,q,b)
            assert margin(M+3,k,q,b)>=val>=1
        print(k,q,b,[margin(M,k,q,b) for M in (10,11,12)],'slope over three',3*(b+1-q)-4*k)
    for M in (10,11,12):
        assert h(M)-h(M-1)-1==M-3+(M-1)//3
        assert 3*(h(M)-h(M-1)-1)<=4*M-7
        assert 3*(h(M)-h(M-7)-22)<=28*M-205
        assert 3*(h(M)-h(M-4)-5)<=16*M-70
        assert h(M)-h(M-3)-2==4*M-14
    assert [h(i)for i in range(11)]==[-1,-2,-2,-1,2,6,11,18,26,35,46]
def bare():
    for k in range(4,10):
        e=[descent(n,k)for n in (11,12,13)]
        inc=3*(a[k+1]+1-a[k])-4*k
        assert min(e)>0 and inc>=0
        print('descent',k,e,'increment over three',inc)
    cases=[]
    for n in range(11,19):
        D=h(n)-h(n-1)-1
        for k in range(4,10):
            q=n-k
            J=q*(a[k+1]+1-a[k])-k*D+2*a[k]
            if J<=0 and q<10 and q<k+1 and h(q)>descent(n,k):
                cases.append((n,D,k,q,J,descent(n,k),h(q)-1-descent(n,k)))
    print('remaining cases',cases)
    assert cases==[(11,11,6,5,0,1,4),(16,18,9,7,0,3,14)]
    for n,D,k,q,_,_,maxdegree in cases:
        t={11:[5,12,20],16:[17,27,38,50]}[n]
        assert t[-1]==a[k+1] and t[0]>=maxdegree and h(q)>maxdegree
        m=[(n-i)*(t[i+1-q]+1-t[i-q])-i*D+2*t[i-q]for i in range(k,q-1,-1)]
        print('weak descent',n,m)
        assert min(m)>0
        assert m==({11:[3,3],16:[5,6,7]})[n]
    for b in (3,4,5,6):
        # Affine coefficients of the magnetic cutoff in the QP sector.
        N=3*b+1;F=7*b-3
        for k,t,maxq in [(10,95,9),(9,72,5)]:
            assert (b+3)+(N-k)*F-2*s(N-k)-k*F+2*t==2*maxq
if __name__=='__main__':local();bare()

