"""Affine constraints and endpoint readings for the nine-particle cutoff."""
from math import comb,factorial,prod
from itertools import combinations,product
from collections import defaultdict
from functools import lru_cache
from flint import fmpz_mat,fmpz_poly
P=65521
def labels(l,t):
    # A shift h cannot exceed t-binomial(l,2) minus the smallest l-1 shifts.
    S=t-comb(l,2)
    tags=[(h,r) for h in range(-2,12) for r in range(3) if h+r>=0]
    m=S-sum(h for h,r in tags[:l-1])
    return tuple(T for T in combinations([z for z in tags if z[0]<=m],l) if sum(h for h,r in T)==S)

def cols(l,t,X):
    # direct polynomial division in Z[z], repeated roots allowed
    assert len(X)==l
    f=prod((fmpz_poly([-x,1]) for x in X),start=fmpz_poly([1]))
    p=f;der=[]
    for r in range(3):
        p=p.derivative()
        der.append(p//factorial(r+1))
    basis=labels(l,t)
    W={}
    for T in basis:
        for h,r in T:
            if (h,r) not in W:
                g=(fmpz_poly([0]*(h+r)+[1])*der[r])%f
                W[h,r]=[g[i] for i in range(l)]
    return [int(fmpz_mat([W[a] for a in T]).det()) for T in basis]

@lru_cache(None)
def weights(n,r):
    # Lagrange polynomials on 0..n, denominator n!
    v=prod((fmpz_poly([-x,1]) for x in range(n+1)),start=fmpz_poly([1]))
    return [int((v//fmpz_poly([-i,1]))[r])*comb(n,i)*(-1)**(n-i) for i in range(n+1)]
def read(Y,r):
    n=len(Y)-1
    den=factorial(n)
    A=[sum(a*b for a,b in zip(weights(n,r),v)) for v in zip(*Y)]
    assert all(a%den==0 for a in A)
    return [a//den for a in A]

def probes(l,t,k,j):
    # E_{j+1} and translation probes on the raw determinant columns.
    # At excess 1, a simultaneous translation has degree <=1 in its parameter.
    res=[]
    for i in range(1,15):
        X=tuple(pow(i+2,q+1,127) for q in range(k+j))
        Y=X[:k-3]+X[k-3:k-2]*3+X[k:]*3
        res.append(cols(l,t,Y))
        Z=X[:k]+X[k:]*3
        if t==47:
            res.append([a-b for a,b in zip(cols(l,t,tuple(1+u for u in Z)),cols(l,t,Z))])
    return res

def endpoint(k,j,d):
    l=k+3*j;t=4*k*j+6*j*(j-1)+d
    basis=labels(l,t)
    A=probes(l,t,k,j)
    def u11(X):
        return read([cols(l,t,(0,0,0,i,2*i,4*i)+X) for i in range(t+1)],11)
    if k in (4,5):
        U=(3,) if k==5 else ()
        vals=[u11((1,1,1,1+eps)+U) for eps in range(t-10)]
        rows=[read(vals,r) for r in (2,3)]
    else:
        vals=[u11((1,1,1+eps,2)) for eps in range(t-10)]
        # multiply the constant 2^-7 only after extracting [eps^2]/(1+eps)^7
        rr=[read(vals,r) for r in range(3)]
        rows=[[c-7*b+28*a for a,b,c in zip(*rr)],u11((1,1,2,2))]
    ranks=[fmpz_mat(A+rows[:r]).rank() for r in range(3)]
    expected={4:[1,2,3],5:[2,3,3],7:[11,12,12]}[k]
    print("independent integer raw columns and joint ranks", (k,j,d,l,t),len(basis),ranks)
    assert ranks==expected and len(basis)==ranks[-1]
    if k==7:
        from res_space import leaf,inputs
        m=leaf(k,j,1,True).maps[0].tolist()
        coef=dict(zip(inputs(l,1),m))
        assert len(m)==len(basis) and len(m[0])==1
        vals=[sum(z*coef[b][0] for z,b in zip(row,basis))*pow(2,-r,P)%P for row,r in zip(rows,[7,15])]
        print("comparison only: same input normalization as many_cross.py, [triple-2, two pairs]",vals)
        assert vals==[7797,55125]
    else:
        print("raw integer pole rows",rows)

def affines():
    # Verify the weight table on an affine basis. Test only rows with nonnegative slack
    # in the actual proof; symbolic identities below hold even at formal negative counts.
    k=(3,4,3,1,2,1);d=(-1,4,2,-1,0,0)
    orders=((14,16,11,4,7,3),(16,22,17,6,11,5),(11,17,14,4,9,4),
            (4,6,4,2,3,1),(7,11,9,3,6,3),(3,5,4,1,3,2))
    for point in range(-1,6):
        m,l,a,b,w,c=(int(index==point) for index in range(6))
        s=3*m-3*l-4*a-3*b-w-2*c
        nums=(l,a,b,w,c,s)
        rem=[k[i]*(4*m-4)-2*d[i]+orders[i][i]-sum(x*y for x,y in zip(orders[i],nums)) for i in range(6)]
        assert rem==[3*m+4-5*l-4*a-2*b-w-c,m-2-l-2*a-2*b-w-c,l-2-a-2*b-c,
                     m-l-2*a-b-w-c,2*l+a-m-2,3*l+3*a+2*b+w+c-2*m-2]
        if a==0:assert rem[0]+rem[3]-s==m+4-3*l-w
    for m in [15,16]:
        assert 5*(m+4)-3*(2*m+6)<0
    print("all six affine weight rows, extra U-W contact, m>=15 intercept verified")

if __name__=='__main__':
    affines()
    for v in [(4,2,2),(5,2,6),(7,1,19)]:endpoint(*v)
