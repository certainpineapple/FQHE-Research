"""Independent checks of uniform_insertion.md using Python's standard library.
All tests are supplementary to the proof. No finite interpolation claims.
"""
from itertools import combinations
from math import comb, prod
from fractions import Fraction
from charged_check import det

if not __debug__:
    raise SystemExit('Enable assertions')


def sylvester():
    good = old = expansions = 0
    for r in range(8):
        for s in range(8-r):
            v = r+s
            W = [3*i+2 for i in range(v)]
            disc = prod(j-i for i,j in combinations(W,2))
            for b in range(min(r,s)+1):
                X = [-2*j-1 for j in range(s-b)]
                Y = [-2*j-2 for j in range(r-b)]
                Q = [prod(w-x for x in X) for w in W]
                E = [prod(w-y for y in Y) for w in W]
                M = [[q*w**i for i in range(r)]+[e*w**i for i in range(s)]
                     for w,q,e in zip(W,Q,E)]
                D = det(M)
                ans = 0
                for I in combinations(range(v),r):
                    J = tuple(j for j in range(v) if j not in I)
                    w = (-1)**(sum(I)-comb(r,2))
                    w *= prod(W[j]-W[i] for U in (I,J) for i,j in combinations(U,2))
                    ans += w*prod(Q[i] for i in I)*prod(E[j] for j in J)
                    expansions += 1
                assert D==ans
                if b:
                    assert D==0
                    old += 1
                else:
                    assert D==disc*prod(y-x for y in Y for x in X) and D!=0
                    good += 1
    print('Sylvester evaluations / earlier branches / summands',good,old,expansions)


def coefficient_product(W,d):
    # Coefficients of a product of evaluations of a polynomial of degree d.
    P={(0,)*(d+1):1}
    for x in W:
        Q={}
        for a,z in P.items():
            for j in range(d+1):
                b=a[:j]+(a[j]+1,)+a[j+1:]
                Q[b]=Q.get(b,0)+z*x**j
        P=Q
    return P


def field_rank(A, p=65521):
    # Rows given as exact coefficient dictionaries, reduced only for this check.
    base={}
    for row in A:
        vec={k:v%p for k,v in row.items() if v%p}
        while vec:
            j=min(vec)
            w=vec[j]
            if j not in base:
                scale=pow(w,-1,p)
                base[j]={k:(v*scale)%p for k,v in vec.items()}
                break
            for k,v in base[j].items():
                a=(vec.get(k,0)-v*w)%p
                if a:
                    vec[k]=a
                else:
                    vec.pop(k,None)
    return len(base)


def blocks():
    checked = 0
    for v in range(2,9):
        W=tuple(i*i+2*i+2 for i in range(v))
        for n in range(1,v):
            choices=list(combinations(range(v),n))
            for diff in (-1,0,1):
                rows=[{} for I in choices]
                prev=0
                # Keep s-r fixed, add the true restrictions before taking rank.
                for r in range(max(-diff,0),min(n,v-n-diff,3)+1):
                    s=r+diff
                    for I,row in zip(choices,rows):
                        X=coefficient_product([W[j] for j in I],s)
                        Y=coefficient_product([W[j] for j in range(v) if j not in I],r)
                        for u,a in X.items():
                            for t,b in Y.items():
                                row[r,u,t]=a*b
                    z=field_rank(rows)
                    need=comb(n-r+s,s)*comb(v-n-s+r,r)
                    assert z-prev >= need,(v,n,r,s,z,prev,need)
                    prev=z
                    checked += 1
    print('joint restriction ranks and increments mod 65521',checked)


def bounds():
    count = 0
    spectra = 0
    for h in range(1,41):
        for extra in (0,1,13):
            m = max(3*h+4,2*h+6)+extra
            v = m-h-2
            zh=0
            part=[0]*(h+1)
            for r in range(h+1):
                for s in range(h+1-r):
                    for p0 in range(h+1-r-s):
                        p2=h-r-s-p0
                        a0,a1,a2=m-2-p0-r,m-s+r,m+2-p2-r
                        y0,y1,y2=a0-v,a1-v,a2-v
                        assert a0+a1+a2==3*m-h
                        assert min(y0,y1,y2)>=0 and max(y1,y2)<=v
                        assert v-y2>=p2+r and y1>=r
                        d=v-y1-s
                        assert d>=h-r>=max(p0,p2)
                        assert y0>=s+p2 and y2>=p0+s and y1-r>=p0+p2
                        assert v+y1-r==m-s
                        assert d+y0+y2==m-p0-p2-3*r
                        z=(comb(a0+p0,p0)*comb(a1-r+s,s)
                           *comb(a2+p2,p2)*comb(d+y0+y2+r,r))
                        assert z==(comb(m-2-r,p0)*comb(m,s)*comb(m+2-r,p2)
                                   *comb(m-p0-p2-2*r,r))
                        part[r]+=z
                        zh+=z
                        count+=1
                t=sum(comb(m,j)*comb(2*m-2*r,h-r-j)*comb(m-h+j-r,r)
                      for j in range(h+1-r))
                assert t==part[r]
                lower=comb(3*m-2*r,h-r)*comb(m-h-r,r)
                rat=Fraction(comb(h,r))
                for i in range(r):
                    rat*=Fraction((3*m-h-i)*(m-h-r-i),(3*m-2*i)*(3*m-2*i-1))
                assert t>=lower and rat==Fraction(lower,comb(3*m,h))
            assert part[0]==comb(3*m,h)
            assert Fraction(zh,part[0]) >= (1+Fraction((3*m-2*h+1)*(m-3*h+1),9*m*m))**h
            assert 2*Fraction(zh,part[0])>=Fraction(59,54)**h
            spectra+=1
    print('admissible tuples / full dimension checks',count,spectra)


if __name__=='__main__':
    sylvester()
    blocks()
    bounds()
    print('All checks passed.')

