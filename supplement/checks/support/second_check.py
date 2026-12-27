"""Verify the local coefficients and the combinatorics in second_rows.md."""
from joint_check import basis,oriented,P
import readout
from math import comb
if not __debug__:raise SystemExit("Python assertions required.")
X=[(0,1,2,5,8,10,14),(0,1,2,5,8,11,13),(0,1,2,5,9,10,13),(0,1,2,5,9,11,12),
   (0,1,2,6,7,11,13),(0,1,2,6,8,10,13),(0,1,2,6,8,11,12),(0,1,2,6,9,10,12),
   (0,1,2,7,8,9,13),(0,1,2,7,8,10,12),(0,1,3,5,8,10,13),(0,1,4,5,8,9,13)]
def small():
    ops=basis(7,40)
    assert len(ops)==len(X)==12
    assert all(sum(w)==40 and sorted(set(w))==list(w) for w in X)
    labels=sorted(set(e for w in ops for e in w))
    cols=[tuple(labels.index(e) for e in w) for w in ops]
    M=[readout.row(w,cols,labels,True) for w in X]
    det=readout.det_mod(M)
    ix=ops.index(tuple(sorted(oriented((0,3,4)))))
    assert det==34112 and ix==11
    print('7,40 B matrix dimension, determinant mod',P,'and column (0-based):',len(ops),det,ix)
    assert [tuple(sorted(oriented(g))) for g in [(1,2,2),(1,1,3),(0,2,3)]]==basis(5,16)
    assert readout.row((0,1),[(0,1)],list(oriented((1,1,0))),True)==[4]
    print('5,16: all three columns identified. 2,1 (1,1,0) coefficient: 4.')

def counts(B):
    q,t=divmod(B,5)
    assert q>=2
    return [(q,0,0,0),(q-1,1,0,0),(q-2,2,0,0),(q,0,1,0),(q,0,0,1)][t]

def sizes():
    cases=0
    for m in range(8,4001):
        a,b,c,d=counts(m+2)
        assert min(a,b,c,d)>=0
        l1=3*a+4*b+c+3*d
        l2=5*a+6*b+3*c+4*d
        assert l2==m+2
        assert l2+l1+c==((m+2)*8+4)//5==8*a+10*b+5*c+7*d
        assert m-3-c>=m-l1>=2
        assert m-2-c>=m-1-l1>=1
        cases+=1
    print('Single-hole size and leftover rows checked:',cases)
    cases=0
    for h in range(1,39):
        for m in range(14*h+6,14*h+12):
            for j in range(1,h+1):
                B=m+3-j
                n5,n6,z,n4=counts(B)
                b=3*n5+4*n6+z+3*n4
                assert 3*B-4<=5*b<=3*B+4 and n5>=h
                assert min(n5,n6,z,n4)>=0 and B+b+z==(8*B+4)//5
                for p2 in range(j):
                    for p1 in range(h-p2+1):
                        p0=h-p1-p2
                        u=j-1-p2;d=m-p1-b;v=m-2-p0-z-d
                        assert v>=h and v+d>=3*h and d-u>=p2
                        assert 5*(d+p1)>=2*m-13+3*j
                        assert 2*d>=3*p1+12*p2 and d>=u
                        assert 3*u+2*(d-u)+v+B+b+z==3*m-h
                        cases+=1
    print('Multi-hole arithmetic samples:',cases)

def row_checks():
    # Shift and polynomial expansion for the coefficient of the extra copy.
    cases=0
    for m in range(8,90):
        T=6*m-4
        F=T+m-3
        for j in range(m):
            # B_1(z^j) composed with z^2 (T-E), displacement j+1.
            def w(b):return (b+2+j)*(T-b)
            assert w(2)-2*w(1)+w(0)==-2
            base=list(range(m+1))
            if j<=m-3:assert j+3 in base
            elif j==m-2:assert base+[j+3]==list(range(m+2))
            else:assert base+[j+3]==list(range(m+1))+[m+2]
            cases+=1
        for b in range(0,T+1,3):
            assert (b-T)*(b-T+1)==(b+m+1)*(b+m)-2*(F+3)*(b+m)+(F+3)*(F+2)
    print('Physical second-row shift and lowering samples:',cases)

def slots():
    cells=[
        [(0,1)],[(0,1,2)],[(0,1,2,5)],[(0,1,2,5,8),(0,1,2,6,7)],
        [(0,1,4)],[(0,1,2,6)],[(0,1,2,5,8)],[(0,1,2,5,8,10)],
        [(0,1,4,7),(0,1,5,6)],[(0,1,2,6,9),(0,1,2,7,8)],
        [(0,1,2,5,8,11),(0,1,2,5,9,10)],[(0,1,2,5,8,10,13),(0,1,2,5,8,11,12)]]
    dets=[4,132,3240,2909088000,14,-684,22392,407952,1120,2413152,2440907136,1365940786176]
    def low(g):
        return sum(g)*(sum(g)-1)+sum(comb(u,2)-i*u for i,u in enumerate(g))
    def pure(n):
        return min(3*a*(a-1)+2*a*(n-2*a)+(n-2*a)*(n-2*a-1) for a in range(n//2+1))
    assert [pure(n)for n in range(3,8)]==[2,6,10,16,24]
    deg=[]
    for i,(xx,d) in enumerate(zip(cells,dets,strict=True)):
        b,c=1+i//4,i%4
        g=(1,b,c);n=sum(g);t=low(g)
        lower=[(n-j-l,j,l) for l in range(n+1) for j in range(n-l+1)
               if (l,j)<(c,b) and low((n-j-l,j,l))<=t]
        assert lower==([(2,2,c)] if b==3 else [(1,2,2)] if (b,c)==(1,3) else [])
        assert all(low(a)==t for a in lower)
        assert all(len(x)==n and sum(x)==t and x==tuple(sorted(set(x))) for x in xx)
        M=[[readout.row(x,[tuple(range(n))],list(oriented(a)),True)[0]for a in lower+[g]]for x in xx]
        assert len(M)==len(lower)+1
        det=M[0][0] if len(M)==1 else M[0][0]*M[1][1]-M[0][1]*M[1][0]
        assert d==det!=0
        if c:
            deg.append(t-comb(n,2))
            assert deg[-1]<pure(n)
        print('Slots',g,'t',t,'lower',lower,'det',det)
    assert deg==[0,2,6,3,6,11,8,12,18]
    cases=0
    for h in range(100):
        for m in range((3*h+9)//2,(3*h+9)//2+3):
            for p2 in range(h+1):
                for p1 in range(h-p2+1):
                    p0=h-p1-p2
                    g0,g1,g2=m-2-p0,m-p1,m+2-p2
                    L=p2+(g2+2)//3
                    assert g1>=L and g0-p1>=max(L,(g1+2)//3)
                    cases+=1
    print('Grid interpolation arithmetic samples:',cases)

if __name__=='__main__':
    small();sizes();row_checks();slots()

