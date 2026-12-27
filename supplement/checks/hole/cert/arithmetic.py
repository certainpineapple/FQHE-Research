"""Integer and affine checks in Chapters 1-4. No finite-size extrapolation."""
from itertools import product
from math import comb
import sympy as s
def ceil(a,b):return -((-a)//b)
def check():
    n=s.Symbol('n',integer=True)
    def gap(f,minimum,positive=True):
        p=s.Poly(s.expand(f),n)
        assert p.degree()<=1 and p.nth(1)>=0 and p.eval(minimum)>=int(positive),(p,minimum)
    N=3*n-1
    D=4*n-5
    def delta(k):
        return sum(([-2,-1,-1]+[i//3-1 for i in range(3,k)])[:k])
    def sk(k):return k*(k-1)+delta(k)
    assert [sk(k) for k in range(4,16)]==[8,16,26,39,54,71,91,113,137,164,193,224]
    for k,b,r,m0 in [(9,50,39,4),(8,39,29,4),(7,29,20,4),(6,20,12,4),
                     (5,12,5,4),(5,12,6,6),(4,6,0,6)]:
        gap((N-k)*(b+1-r)-k*D+2*r,m0)
        gap(N-k-2,m0,False)
    for k in range(4,10):assert (11-k)>11*k-100
    assert (14-4)*6==4*15 and 2*(sk(10)-45)>10*9
    # Injection E_{j+1} through degree t gives the general bound on (k,j).
    def origin(k,j):
        return comb(k+3*j,2)+4*k*j+12*comb(j,2)
    for k,j,t,d in [(8,0,55,28),(9,0,74,39),(10,0,95,51),(5,1,54,7),(6,1,73,14),
                     (7,1,93,21),(8,1,116,30),(9,1,140,39),(5,2,114,8),(6,2,140,15),
                     (7,2,167,22),(8,2,197,31)]:
        assert t+1-origin(k,j)==d
    for k,j,d in [(2,1,-2),(2,2,-2),(2,3,-2),(2,4,-2),
                  (3,1,-1),(3,2,-1),(3,3,-1),(4,1,2),(4,2,2),(4,3,2)]:
        assert sk(k+3*j)-origin(k,j)==d
    def force(k,j,u,v,d):
        # LHS-RHS nondecreasing in d. Fails at d-1.
        assert (k-2)*(d-1)<k*u+j*max(1,v-d+1)
    force(3,4,-2,2,1)
    for j in [5,6]:force(3,j,-1,-100,j-3)
    force(4,4,0,5,4)
    for j in range(5,9):force(4,j,1,-100,5)
    force(5,3,2,9,7)
    force(5,4,3,9,8)
    force(6,3,8,15,14)
    for j in range(5,11):force(5,j,4,-100,9)
    for j in range(4,13):force(6,j,9,-100,15)
    for j in range(3,15):force(7,j,15,-100,22)
    for k,j,d,u in [(8,2,30,22),(9,2,40,31),(10,1,51,40),(10,2,51,40)]:
        force(k,j,u,-100,d)
    # A strict inequality forces the order to be larger than r.
    def obstruction(k,j,r,q,m0):
        return (N-k)*(q-r)-(k*D+j-2*r)
    for k,j,r,q,m0 in [(9,0,39,51,4),(8,0,29,40,4),(7,0,20,30,4),
                         (5,1,7,14,5),(4,1,2,8,5),
                         (6,1,14,22,3),(5,1,8,15,3),(3,1,-1,4,3)]:
        gap(obstruction(k,j,r,q,m0),m0)
        gap(N-k-2,m0,False)
    assert s.expand(obstruction(6,0,13,21,5))==0
    assert s.expand(obstruction(4,2,3,9,3))==2*n-6
    # First group with seven electrons.
    b,c,p,j=s.symbols('b c p j')
    u=3*n-8-3*b-2*c
    assert s.expand(7*D+j-42-(29*b+19*c+9*u))==n-5+j-2*b-c
    assert s.expand(D+3*p-9-p-2*(b+c+u-1))==2*(2*b+c+p-n+2)
    # First group with three electrons at order zero.
    u=3*n-4-3*b-2*c
    assert s.expand(3*D+2-14*b-9*c-4*u)==3-2*b-c
    assert s.expand(D+3*p-4-p-(3+p)*b-(2+p)*c-2*(u-1))==s.expand(3*b+2*c+p*(2-b-c)-(2*n-1))
    left=[];none=[]
    # 2b+c<=3 implies b<=1 and c<=3. Hence 3b+2c+p*(2-b-c)<=6.
    for b,c,p in product(range(2),range(4),range(3)):
        if 2*b+c>3:continue
        h=3*b+2*c+p*(2-b-c)
        assert h<=6
        for m in range(3,(h+1)//2+1):
            u=3*m-4-3*b-2*c
            if u>=1:left.append((m,b,c,u,p))
        if p==0 and (3*b+2*c+4)%3==0 and 3*b+2*c+4>=9:none.append((b,c))
    assert left==[(3,1,0,2,2)] and none==[(1,1)]
    # Five residual coordinates after fixing centers.
    pairs=[(j,d) for j in range(3,11) for d in range(9,min(7+j,(25-j)//2)+1)]
    assert pairs==[(3,9),(3,10),(4,9),(4,10),(5,9),(5,10),(6,9),(7,9)]
    # Orbital multiplicities, shell degree and dimensions.
    assert s.expand((n+2)+n+2*(n-2))==4*n-2
    assert s.expand(2*(N*(N-1)-4+3*(n-3)*(n-2)/2+2*(n-2))-N*(7*n-7))==-n-1
    print('All affine, order, integer and spin checks passed.')
if __name__=='__main__':check()
