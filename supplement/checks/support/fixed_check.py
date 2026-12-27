"""Small cross-checks of fixed_divisor and short_pin, exact over integers
or F_65521. Reuses the determinant coefficient routine of the nine-particle test.
"""
from collections import defaultdict
from itertools import combinations,product
from math import comb,prod
from random import Random
from readout import P,row
from mark_check import rank
from multi_check import s,t

if not __debug__:raise SystemExit('Keep assertions enabled.')

def inner(sizes):
    for k,F in sizes:
        q=F-2*(k-1)+2
        basis=[(j-a,a) for a in range(3) for j in range(q+1)]
        ix=basis.index((-2,2))
        iy=basis.index((q,0))
        cols,rows=defaultdict(list),defaultdict(list)
        for ids in combinations(range(len(basis)),k):
            cols[k*(k-1)+sum(basis[i][0] for i in ids)].append(ids)
        for seq in combinations(range(F+1),k):rows[sum(seq)].append(seq)
        total=[0,0,0,0]
        triple=0
        for w,oo in rows.items():
            cs=cols[w]
            blocks=[list(range(len(cs))),
                    [j for j,r in enumerate(cs) if ix not in r],
                    [j for j,r in enumerate(cs) if iy not in r],
                    [j for j,r in enumerate(cs) if ix not in r or iy not in r]]
            matrix=[row(seq,cs,basis,physical_flux=F) for seq in oo]
            for i,ids in enumerate(blocks):
                a=rank({j:r[j] for j in ids} for r in matrix)
                total[i]+=a
            triple+=rank(dict(enumerate(r)) for seq,r in zip(oo,matrix) if seq[:3]==(0,1,2))
        assert total[1]==total[2] and total[3]==total[0]
        assert total[0]==(comb(F+1,k) if k<=3 else comb(F+1,k)-(4*F-11))
        assert total[1]+triple<=total[0]
        if (k,F)==(4,10):assert (*total,triple)==(301,294,294,301,6)
        print('Physical column ranks, k F, unrestricted 0 infinity sum, triple rank',k,F,*total,triple)

def extra_direction():
    basis=[(0,0),(-1,1),(0,1),(-2,2),(0,2)]
    cs=[(0,1,2,3),(0,1,3,4)]
    M=[row(x,cs,basis,reverse_order=True) for x in combinations(range(7),4) if sum(x)==9]
    assert M==[[-684,6624],[1368,-11088],[-3420,22320]]
    assert [184*u+19*v for u,v in M]==[0,41040,-205200]
    print('Four-electron degree-nine witness',M)

def colbounds():
    n=0
    for k in range(2,65):
        q=12*k+32
        assert q+1>=15*(k//3+1)
        for a,b in product(range(5),repeat=2):
            if a*b:continue
            t=a+b
            assert 15-t>=11 and min(q-a,q-b)>=5*(k-2)+1
            for i,j in product(range(5*(k-2)+1),repeat=2):
                if not (i+j) or (a+i)*(b+j):continue
                retained=15-t-min(5,i+j)
                if t+i+j>=5:assert retained>=5 and q>=4*(k-1)
                else:assert retained>=15-(t+i+j)
                n+=1
    print('Two exceptional column substitutions',n)

def energy(q):
    return sum((i-a)**2 for a,i in enumerate(q))//2-1

def A(n,q):
    return tuple(n-2+2*i-x for i,x in enumerate(q))

def dot(a,b):
    return sum(i*j for i,j in zip(a,b))

def numbers():
    allq=sorted((q for q in product(range(-5,6),repeat=3) if sum(q)==1 and energy(q)<=1),
                key=lambda q:(q[1]+2*q[2],q[1]))
    assert allq==[(0,1,0),(0,0,1),(0,-1,2),(-1,1,1),(-1,0,2),(-2,1,2)]
    tests=0
    for r in range(1,102):
        for n in range(2*r+6,2*r+10):
            m=n+r
            assert s(m)-s(m-1)==3*(7*m-7)-4
            for q in allq+[(1,0,0),(1,-1,1)]:
                a=A(n,q)
                E=energy(q)
                assert sum(a)==3*n-1 and t(a)==s(n)+E
                assert 2*min(a)>=max(a[1:])
                if E==1:assert dot(a,q)==n-1
                if E<=1:
                    b=m-1
                    assert all(x-E-i<=7*m-7-2*(3*b-2) for i,x in enumerate(A(b,q)))
                tests+=1
            for q,counts in data(n).items():
                a=A(n,q)
                assert counts[1]>=2*r-1
                assert all(sum(mu[i]*tot for mu,tot in zip(types,counts))==a[i] for i in range(3))
    print('Low degree populations, physical bounds, and group assignments',tests)

types=[(1,0,0),(1,1,1),(1,2,1),(1,1,2),(1,2,2)]
def data(n):
    return {(0,0,1):(1,n-7,0,1,3),
            (-1,1,1):(1,n-5,0,2,1),
            (-1,0,2):(1,n-5,1,1,1)}

def mixed():
    gen=Random(712071)
    checked=dims=rot=0
    for r in [1,2,3,4,5,9,16]:
        n=2*r+6
        xs=gen.sample(range(5,200),r)
        for q,counts in data(n).items():
            def read(centres):
                z=[]
                for a in xs:
                    c=1
                    h=[0]*3
                    for g,w in centres:
                        c=c*pow(w-a,dot(g,q),P)%P
                        for j in range(3):h[j]=(h[j]+g[j]*pow(w-a,-1,P))%P
                    z.extend([c]+[c*i%P for i in h])
                return dict(enumerate(z))
            rows=[]
            for trial in range(4*r+7):
                y=gen.randrange(201,10001)
                pts=[(g,(y if i==1 else gen.randrange(10002,P))) for i,(g,t) in enumerate(zip(types,counts)) for _ in range(t)]
                rows.append(read(pts))
            d=rank(rows)
            assert d==4*r
            dims+=d
            checked+=1
        for q in [(0,1,0),(0,0,1),(0,-1,2),(-1,1,1),(-1,0,2),(-2,1,2)]:
            a=A(n,q)
            for i,c in enumerate(xs):
                X=[gen.sample(range(202,4002),b) for b in a]
                B=[v+[p for p in xs if p!=c] for v in X]
                D=[gen.randrange(1,101) for _ in q] if not energy(q) else [0]*3
                u,w=gen.randrange(1,101),gen.randrange(1,101)
                def V(x):return prod(y-z for z,y in combinations(x,2))%P
                Y=[[(u+w*pow(x-c,-1,P))%P for x in v] for v in B]
                leading=(1+sum(d*sum(v) for d,v in zip(D,Y)))%P
                left=right=leading
                for j,v in enumerate(B):
                    left=left*V(Y[j])*prod(pow(x-c,n+r-1-3+2*j+7,P) for x in v)%P
                    right=right*V(v)*pow(-w,comb(len(v),2),P)*prod(pow(x-c,7+q[j],P) for x in v)%P
                assert left==right
                rot+=1
    print('Independent simultaneous position matrices',checked,'total ranks',dims,'and coordinate changes',rot)

if __name__=='__main__':
    numbers()
    mixed()
    colbounds()
    extra_direction()
    inner([(2,8),(3,8),(3,14),(4,10)])
    print('All checks passed.')

