"""Independent tests of invariant_top.md and mixed_spin.md.
All modules used here are included in the standard fast check.
"""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement as multisets,product
from math import comb,prod
from random import Random
from mark_check import rank,P,power
from direct_check import triples
from slots_check import merge,product2,power as polypower
if not __debug__:raise SystemExit('Enable the Python assertions.')

def colors():
    n=t=0
    for k in range(1,25):
        for h in list(range(1,22))+[32,49,72,89,99,128,257]:
            l=h//2
            s=4*k+l
            m=max(6*k+l+2*h+4+max(0,2-h),(l+1)*(3*k-1)+h-1)
            assert min((m-l-2*h-4-max(0,2-h))//6,(m-h+l+2)//(3*(l+1)))==k
            M=m+2-h;G=(m-2,m,M);j=sum(G)-k
            GP=[y-s-h*(i==0) for i,y in enumerate(G)]
            assert 2*min(GP)>=2*k+max(GP[1:])
            for a in triples(k):
                u=s-2*k-a[0]
                e=a[2]+2*k+a[0]
                assert M>(e-1)*(l+1) and e<=M
                assert u+M-a[2]-s==M-e
                for p,d,r in [(7,0,1),(9,a[1],1),(9,a[2],2),(11,a[1]+a[2],2)]:
                    assert 7*s+p>(p-1)*(k//2+1)+d+r*h
                    assert u+r>(r-1)*(l+1)+d
                for i in range(3):
                    b=2*(j-h)+G[i]-a[i]-h*(i==0)
                    assert b+a[i]>=3*h*k
                    assert b+(3,2,3)[i]*h+a[i]==2*j+m-2+2*i
                n+=1
    for h in range(1,12):
        for H in triples(h):
            for case in range(2):
                if case==0 and min(H)>1:continue
                if case==1 and h>6:continue
                beta=H.index(min(H))
                for k in (1,2,3,7,13):
                    m=max(12*k+2*h+6,(4 if not case else 9)*k*(h+1)+2)
                    G=[m+2*i-2-H[i] for i in range(3)]
                    j=sum(G)-k
                    for a in triples(k):
                        for i in range(3):
                            d=G[i]-a[i]
                            if case==0:
                                c=2*k+a[beta]
                                assert d>=c and d-h*(i==beta)>=2*k-a[i]
                                b=2*(j-h)+d-h*(i==beta)
                                E=2*h+h*(i==beta)+H[i]
                            else:
                                c=8*k
                                assert d-7*k>=2*k-a[i] and 49*k-8*h>=0
                                b=2*(j-21*k)+d-7*k+49*k-8*h
                                E=8*h+H[i]
                            e=a[i]+c*(H[i]>0)
                            assert G[i]>=e and G[i]+H[i]>=(h+1)*e
                            assert b+a[i]>=k*E and b+a[i]+E==2*j+m-2+2*i
                        t+=1
    print('Top and all-layer inequalities and restored degrees',n,t)

def selector():
    # Other than choosing coordinates, this does not expand product coefficients.
    rng=Random(98231)
    n=t=0
    for h in range(1,9):
        for r in (1,2,3):
            for c in (r,r+2):
                Y=[2*i+1 for i in range(r)]
                W=[5+2*i for i in range(h)]
                W=[-x for x in W]
                U=Y+Y
                V=Y+[199]*int(c-r)
                V=V[:c]
                T=U+W
                D=lambda w:prod((x-101)**(c+1) for x in w)
                E=lambda w:prod((x-202) for x in w)
                lhs=0
                for A in combinations(range(len(T)),h):
                    w=[T[i] for i in A]
                    w1=[T[i] for i in range(len(T)) if i not in A]
                    lhs+=D(w1)*E(w)*prod(x-y for x in w for y in V)
                assert lhs==D(U)*E(W)*prod(x-y for x in W for y in V)
                n+=1
    # The 7-fold zeros distinguish up to six other roots. At 7 a wrong
    # subset survives. Include a case in which the two terms cancel.
    for p in [2,3,5,7]:
        for h in range(1,p+1):
            Y=[0]*p
            W=[rng.randint(1,9) for _ in range(h)]
            T=Y+W
            ns=0;lhs=0
            for A in combinations(range(len(T)),h):
                y=prod(T[i]-T[j] for i in A for j in range(len(T)) if j not in A)
                if y:ns+=1
                lhs+=y
            assert ns==1+int(h==p)
            assert lhs==prod(W)**p*(1+int(h==p)*(-1)**(p*h))
            t+=1
    print('Independent root-selection identities and sharp collisions',n,t)

def coeffs(k,h,s):
    # R and Q are independent, leading coefficients normalized to one.
    n=k+h
    one={(0,)*n:1}
    def u(i):return {tuple(int(i==j) for j in range(n)):1}
    R=[one]+[u(i) for i in range(k)]
    Q=[one]+[u(k+i) for i in range(h)]
    U=polypower(R,7)
    V=polypower(R,2)
    B=merge(U,Q)
    def family(A,s):
        f=defaultdict(list)
        for js in multisets(range(len(A)),s):
            v=one
            for j in js:v=product2(v,A[j])
            f[sum(js)].append(v)
        return f
    # Explicit Res(Q,R^2) for a monic R of degree one.
    assert k==1
    val=Q[0]
    for i in range(1,h+1):
        val=product2(val,{(1,)+(0,)*h:-1})
        for m,b in Q[i].items():val[m]=val.get(m,0)+b
    res=product2(val,val)
    X=family(B,s);Y=family(V,h)
    Z=family(R,7*s);T=family(Q,s-2)
    dst=defaultdict(list)
    for i,Ui in Z.items():
        for j,Qj in T.items():
            for v,w in product(Ui,Qj):dst[i+j+2*h].append(product2(product2(v,w),res))
    stats=[0,0,0]
    for w,target in dst.items():
        cols=[product2(v,x) for i,U0 in X.items() for v in U0 for x in Y.get(w-i,())]
        b=rank(cols)
        assert rank(cols+target)==b
        stats[0]+=len(cols);stats[1]+=b;stats[2]+=len(target)
    print('Original coefficient map, h s, columns rank targets',h,s,*stats)

def common():
    n=r=0
    for H,E in [((1,1,0),(1,1,0)),((1,1,1),(1,1,1)),((1,1,1),(2,1,2)),
                ((2,1,1),(1,1,1)),((2,2,0),(1,1,0)),((1,0,2),(3,0,1))]:
        G=[max(e,e*(1+sum(H))-h) for h,e in zip(H,E)]
        delta=[g-e for g,e in zip(G,E)]
        polys=[power(h,e) for h,e in zip(H,E)]
        rows=defaultdict(lambda:defaultdict(int))
        for w in product(*(range(len(p)) for p in polys)):
            for term in product(*(list(p[i].items()) for p,i in zip(polys,w))):
                rows[sum(w)][tuple(u for u,c in term)]+=prod(c for u,c in term)
        def vectors():
            for z in product(*(multisets(range(h+1),d) for h,d in zip(H,delta))):
                for row in rows.values():
                    yield {tuple(tuple(sorted(j+t)) for j,t in zip(m,z)):c for m,c in row.items()}
        size=prod(comb(h+g,g) for h,g in zip(H,G))
        assert rank(vectors())==size
        n+=1;r+=size
    print('Common-point powers, multidegrees and ranks',n,r)

def odd():
    checks=0
    for h in range(21,66):
        for m in range(2*h+6,2*h+150):
            if (m-1+2*h)%4:continue
            F=7*m-2*h-5;N=3*m-h
            g=F//2
            assert 2*g==F and g%2
            assert 7*(m-6)-2*(h-21)-5==F
            assert 3*(m-6)-(h-21)==N+3
            assert m-6>=12*3+2*(h-21)+6
            checks+=1
    q=0
    # Three-electron invariant in unnormalized monomial orbitals.
    for g in (3,5,7,9,15):
        F=2*g
        w=defaultdict(int)
        for a,b,c in product(range(g+1),repeat=3):
            ex=(a+b,g-a+c,2*g-b-c)
            w[ex]+=(-1)**(a+b+c)*comb(g,a)*comb(g,b)*comb(g,c)
        w={x:b for x,b in w.items() if b}
        assert w[0,g,2*g]==1
        for (a,b,c),v in w.items():
            assert w[b,a,c]==w[a,c,b]==-v and a+b+c==3*g
        for sign in [1,-1]:
            y=defaultdict(int)
            for x,v in w.items():
                for i in range(3):
                    z=list(x)
                    z[i]+=sign
                    y[tuple(z)]+=v*((F-x[i]) if sign==1 else x[i])
            assert not any(y.values())
        chi={x:v for x,v in w.items() if tuple(sorted(x))==x}
        w2=defaultdict(int)
        for x,v in chi.items():
            for y,u in chi.items():
                if not set(x).isdisjoint(y):continue
                w2[tuple(sorted(x+y))]+=v*u*(-1)**sum(i>j for i in x for j in y)
                q+=1
        assert not any(w2.values())
    print('Three-form flux checks, disjoint ordered pairs in the exterior square',checks,q)

if __name__=='__main__':
    colors()
    selector()
    for h,s in [(1,2),(2,2),(3,2),(2,3),(4,2),(7,2)]:coeffs(1,h,s)
    common()
    odd()
    print('All checks passed.')

