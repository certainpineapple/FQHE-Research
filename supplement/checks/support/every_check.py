"""Integer checks for every_spin.md and the pair-spin expectation differences.
No input from the entanglement spectra. Python standard library.
"""
from fractions import Fraction as Q
from math import prod, comb
from random import Random
from charged_check import fall

if not __debug__:
    raise SystemExit('Enable assertions')


def bareiss(A):
    # Determinants for row replacement, including singular ones.
    A=[list(x) for x in A]
    n=len(A)
    sign=den=1
    for i in range(n-1):
        r=next((j for j in range(i,n) if A[j][i]),None)
        if r is None:
            return 0
        if r!=i:
            A[r],A[i]=A[i],A[r]
            sign=-sign
        p=A[i][i]
        for j in range(i+1,n):
            for l in range(i+1,n):
                a=p*A[j][l]-A[j][i]*A[i][l]
                assert a%den==0
                A[j][l]=a//den
            A[j][i]=0
        den=p
    return sign*A[-1][-1]


def outer():
    rng=Random(37122026)
    count=positive=0
    for m in range(4,9):
        N,mu=3*m-1,m-3
        T=2*(N-1)
        F=T+mu
        # Ordinary projected colour basis minus C_*. Keep the actual r=1 row,
        # without initially changing it to the special interpolation row B_*.
        basis=[(r,i) for r in range(3) for i in range(m) if (r,i)!=(0,m-1)]
        k0=basis.index((1,m-1))
        for k in (1,2,3):
            j=N-k
            b0=2*(j-1)-1
            others=[(rng.randrange(2,T+1),u+3) for u in range(N-1)]
            for u in (0,2*k-1,2*k):
                # Apply the formal coordinate before J_j. On the first
                # column evaluate the coefficient of z^(F+2) on z^b0 after
                # composition by z^u. No physical electron is measured above F.
                sites=[(b0+u,None)]+others
                A=[]; B=[]; R=[]
                for r,i in basis:
                    d=i-r
                    def P(b):
                        x=b+d
                        return fall(x+r,r)*fall(F-x+2-r,2-r)
                    aa=[];bb=[];rr=[]
                    for b,x in sites:
                        def val(s):
                            return int(b+d+s==F+2) if x is None else x**(b+d+s)
                        aa.append(P(b)*val(0))
                        bb.append(P(b+1)*val(1))
                        L=(-1)**r*prod(b+d+2-F-i for i in (1,2,3))
                        rr.append(((T-b)*P(b+2)+L)*val(2))
                    A.append(aa);B.append(bb);R.append(rr)
                assert bareiss(A)==0
                value=0
                for a in range(N):
                    t=[row[:] for row in A]
                    t[a]=R[a]
                    value+=bareiss(t)
                    t[a]=B[a]
                    for b in range(a+1,N):
                        t[b]=B[b]
                        value+=2*bareiss(t)
                        t[b]=A[b]
                minor=bareiss([row[1:] for i,row in enumerate(A) if i!=k0])
                expected=(-1)**k0*(-F-3)*minor if u==2*k else 0
                assert value==expected and minor,(m,k,u,bool(minor),value==expected)
                count+=1
                positive+=int(value!=0)
    print("all row replacements / nonzero top extraction",count,positive)


def jets():
    for k in range(1,11):
        x=list(range(k+1))
        M=[[comb(i,r)*v**(i-r) if i>=r else 0 for i in range(3*len(x))]
           for v in x for r in range(3)]
        ans=prod((b-a)**9 for b in x for a in x if a<b)
        assert bareiss(M)==ans!=0
    print('distinct-point 3-jet matrices over Z: 10')


def spin():
    for m in range(4,104):
        q=[m+2,m,m-2,m-2]
        a=[Q(t*t-1,4) for t in q]
        def value(n):
            return sum(d*x for d,x in zip(q[:n],a[:n]))/sum(q[:n])
        assert value(1)-value(3)==m-1
        assert value(3)-value(4)==Q((m-2)*(m+1),4*m-2)
    print("spin expectation differences: 100")


def filtration():
    # Row orders 0,1,2 separately. Check the products with the indicated
    # common shifts without using the higher-order rows as auxiliary lifts.
    total=0
    for T in range(2,19,2):
        for nu in (0,1,2*T,2*T+1):
            for r in range(3):
                complete=[[fall(c,e)*fall(T-c,r-e) for e in range(r+1)]
                          for c in range(r+1)]
                assert bareiss(complete)
                for d in range(-r,nu+r+1):
                    E=[e for e in range(r+1) if 0<=d+e<=nu+r]
                    bad=[c for c in range(T+1) if not 0<=c+d<=T+nu]
                    assert len(E)==r+1-len(bad)
                    assert all(fall(c,e)*fall(T-c,r-e)==0 for c in bad for e in E)
                    total+=1
    print('graded row orders at a fixed shift',total)
    count=0
    for k in range(1,25):
        m=12*k+8
        j=3*m-1-k
        nu=m-3+2*j
        G=(m-3,m+1,m+1)
        b,H=m+2*k,7*k+1
        # Only this power in the replacement of the order-zero rows is new.
        assert [i for i in range(m-2) if i+3>=m]==[m-3]
        for a0 in range(k+1):
            for a1 in range(k+1-a0):
                a=(a0,a1,k-a0-a1)
                gamma=[G[i]-a[i] for i in range(3)]
                p=[2*k+c for c in a]
                assert [b-2+2*i-gamma[i] for i in range(3)]==[p[0]+1,p[1]-1,p[2]+1]
                v=b-H-2
                y=[u-v for u in gamma]
                s=p[1]
                assert v-y[1]>=s+1 and v-y[2]>=p[2]+1
                assert y[0]==s+p[2] and y[1]-1>=p[0]+p[2] and y[2]>=p[0]+s
                d=[x-int(i==1) for i,x in enumerate(gamma)]
                assert all(d[i]-k>=k-a[i] for i in range(3))
                assert [2*sum(d)+d[i]+a[i]-1 for i in range(3)]==[nu-3,nu,nu+1]
                assert nu+1>=3*(k+1)
                count+=1
    for s in range(1,73):
        # Lagrange extraction on s+1 consecutive points is the s-th finite
        # difference divided by s!. All powers below s are killed.
        for u in range(s+1):
            z=sum((-1)**(s-i)*comb(s,i)*(4+i)**u for i in range(s+1))
            assert z==int(s==u)*fall(s,s)
    print("filtered support at the boundary / interpolation degrees",count,72)


if __name__=='__main__':
    outer()
    jets()
    spin()
    filtration()
    print("All checks passed.")

