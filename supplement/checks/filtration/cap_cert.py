"""Univariate certificates for the minimum single-exciton Lambda cutoff."""
from capang import *
from flint import fmpq, fmpz, fmpz_poly, fmpq_poly
from pathlib import Path
from time import monotonic
import json
def interp_int(V,x0=12):
    X=fmpz_poly([0,1])
    W=fmpz_poly([1])
    A=fmpz_poly([0])
    for i,c in enumerate(V):
        u,r=divmod(int(c)-int(A(i+x0)),fac(i))
        assert r==0,(r,i)
        A=A+u*W
        W=W*(X-(i+x0))
    return A
def shift(A,s=12):
    X=fmpz_poly([s,1])
    T=fmpz_poly([0])
    for c in reversed(A.coeffs()):T=T*X+c
    return [int(c) for c in T.coeffs()]
def sign(A,s=12):
    T=shift(A,s)
    if min(T)>0:return 1
    if max(T)<0:return -1
    return 0
def basic(A):
    return [int(z) for z in A.coeffs()]
def factors(A):
    f,Z=A.factor()
    return [[basic(v),k] for v,k in Z]
def compactcheck(N=161):
    A=build(16)
    X=A[:-3,:24]
    J=piv(X);I=piv(X[:,J].T)
    assert len(J)==len(I)==23
    print('I J',I,J,flush=True)
    D=[]
    t=monotonic()
    for n in range(12,12+N):
        Z=build(n)
        assert len(tabs(2))==24 and len(labs())==464
        assert matrix(Z[:-3]).rank()==23
        v=[int(matrix(Z[I][:,J]).det())]
        v+=[int(matrix(Z[I+[i],:24]).det()) for i in (-3,-2,-1)]
        v+=[int(matrix(Z[I+[-3,-2]]).det())]
        D.append(v)
        if n%20==0:print(n,round(monotonic()-t,2),flush=True)
    B=[interp_int(u) for u in zip(*D)]
    if N<161:return B
    rec={'I':I,'J':J,'n0':12,'nmax':11+N,'minors':[basic(v) for v in B]}
    print('degrees',[d.degree() for d in B],'signs',[sign(d) for d in B],flush=True)
    for i,b in enumerate(B):
        print(i,'fac',factors(b),flush=True)
    A,G,H,T,Y=B
    W=fmpz_poly([0,1])
    # ratio s_1/s_0=(n-3)/(P-(n-5)+1)=(n-3)/(3n+4).
    U=T*(W-3)-H*(3*W+4)
    # s_0=binom(P,n-5) / ((n-3)(n-4)(n+3)(n+2)(n+1))
    V=(5*W-1)*(W-3)*G*(3*W+4)*(W-3)*(W-4)*(W+3)*(W+2)*(W+1)
    g=U.gcd(V)
    U,V=U//g,V//g
    rec['ratio']=[basic(U),basic(V)]
    print('need binom ratio >',U,V,'signs',sign(U),sign(V),flush=True)
    Path('cert/cap_ang.json').write_text(json.dumps(rec,indent=1),encoding='utf8')
    return B
if __name__=='__main__':compactcheck(*map(int,sys.argv[1:]))
