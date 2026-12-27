"""Exact checks for separating distinct coherent holes.
Uses the Python standard library. No matrix sizes are used as a conjectural cutoff.
"""
from fractions import Fraction as Q
from math import comb, prod
from itertools import combinations_with_replacement, product
from charged_check import det,multiply,zeros_form

if not __debug__:
    raise SystemExit("Keep assertions enabled.")


def star():
    n=0
    for k in range(1,7):
        for t in range(k+1):
            masses=([3]*t+[2]*(k-t))
            for pts in [range(1,k+1),[1]*k,[1+i%3 for i in range(k)]]:
                roots=[y for y,s in zip(pts,masses) for _ in range(s)]
                A=zeros_form(roots)
                for u in [1,3,-2,0,9]:
                    v=roots+[u]
                    # Test H=e_l, q(z)=1+z^2. Compute both sides separately.
                    rhs=(1+u*u)*sum(a*u**i for i,a in enumerate(A))
                    lhs=[0]*len(A)
                    for i,w in enumerate(v):
                        rest=v[:i]+v[i+1:]
                        f=(1+w*w)*prod(w-x for x in rest)
                        if f:
                            m=zeros_form(rest)
                            lhs=[a+f*b for a,b in zip(lhs,m)]
                    assert lhs==[rhs*b for b in A]
                    n+=1
    return n


def power(vals,a,n):
    # Binomial series for a polynomial with constant coefficient 1.
    assert vals[0]==1
    h=[0]+vals[1:]
    out=[Q(1)]+[Q(0)]*n
    coeff=Q(1)
    v=[1]
    for i in range(1,n+1):
        coeff=coeff*(a-i+1)/i
        v=multiply(v,h)[:n+1]
        for t,s in enumerate(v):
            out[t]+=s*coeff
    return out


def sep():
    n=z=0
    for k in range(1,12):
        d=2*k+1
        for a,b in [(0,1),(-2,3),(2,0),(5,-1)]:
            g=[3]+[2*j-j**2-1 for j in range(1,k+1)]
            u=[1]
            for _ in range(7):
                u=multiply(u,g)
            for p in [a,b]:
                F=multiply(u,[1,-p])
                normal=[Q(x,F[0]) for x in F]
                f=multiply(normal,[b**j for j in range(d+1)])[:d+1]
                x=power(f,Q(1,7),d)
                y=multiply(power([1,-p],Q(1,7),d),power([1,-b],Q(-1,7),d))[:d+1]
                H=[[y[j-i] for i in range(k+1)] for j in range(k+1,d+1)]
                assert (det(H)!=0)==(p!=b)
                for v,row in zip(x[k+1:],H):
                    assert F[0]**d*v==g[0]**(7*d-1)*sum(s*t for s,t in zip(g,row))
                    z+=1
                n+=1
    return n,z


def caps():
    cases=0
    for k in range(1,101):
        m=12*k+8
        q=7*m-2*k-3
        assert q+1>=91*(k//3+1)
        assert q-6>=max(6*(k-1),48*k-90)
        for x,y in product(range(10),repeat=2):
            # v exponents of the two exceptional columns.
            if x*y:
                pass
            elif max(x,y)>=7:
                assert min(x,y)==0 and q>=6*(k-1)
            else:
                assert q-max(x,y)>=48*k-90
            cases+=1
        d=2*k+1
        s=d*k
        m=max(m,2*k*k+2*k+1)
        for a0 in range(k+1):
            assert m-1-a0>=s
            assert 12*k+8-1-a0-(2*k+a0)>=3*k-1
            for a1 in range(k-a0+1):
                a2=k-a0-a1
                j=3*(12*k+8)-1-k
                for a,c in zip((a0,a1,a2),(4,2,2)):
                    assert 2*j+(12*k+8)-a>=c*(k+1)-a
    return cases


def pair():
    # [12]^2 is differentiated symbolically by four independent coordinates.
    poly={(2,0,0,2):1,(1,1,1,1):-2,(0,2,2,0):1}
    for i in range(4):
        poly={e[:i]+(e[i]-1,)+e[i+1:]:a*e[i] for e,a in poly.items() if e[i]}
    assert poly=={(0,0,0,0):-2}
    # (C-Q^6)^7 is a sum of terms in (v_i^7,v_j^7,v_iv_j).
    for i in range(8):
        j=7-i
        assert i>=7 or j>=7 or i*j>0
    return -2


if __name__=='__main__':
    print("Unique root evaluations",star())
    print("Fractional-root matrices and coefficient identities",*sep())
    print("Column boundary tests and mixed derivative",caps(),pair())
    print("All checks passed.")

