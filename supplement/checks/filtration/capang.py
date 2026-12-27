"""D=0, top spin: integral angular relation and directional determinants."""
from tail import *
from acert import piv
from flint import fmpz_poly, fmpq_poly
def gg(n):
    # order 2, repeated V, i=0
    X=[]
    for H,a in tabs(2):
        if sum(h%2 for h in H)!=2:X.append(0);continue
        K=tuple(sorted(H,key=lambda h:h%2==0))
        b,c,d=(h//2 for h in K)
        X.append(sg(K)*(3-3*(b+c-1+d)) if b==0 else 0)
    return X
@cache
def labs():
    return [s for s in labels() if s[0]=='lo' or s[0]=='sp' and s[3]<=6-s[1]-s[2]]
def build(n):
    p=Poly(n,4)
    def calc(key):
        if key[0]=='lo':return p.calc(key)
        _,b,c,d=key
        return p.low(2,[(1,0),(b,n-d),(c,n-6+b+c+d)])
    X=[calc(y) for y in labs()]
    X.append([z*s for z,s in zip(gg(n),p.scales)]+[0])
    X.extend([p.fieldrow(t,1,n) for t in (0,1)])
    return np.array(X,object)
def pilot(n=14):
    P=4*n-2
    Z=build(n)
    G=Z[:-3,:24]
    I=piv(G.T);J=piv(G[I])
    print('n',n,'num',len(Z),'labels',len(fullnames(4)),'pivots',I,J,flush=True)
    print('ranks',matrix(Z[:-3]).rank(),matrix(G).rank(),matrix(Z[:-2,:24]).rank(),matrix(Z[:-1]).rank(),flush=True)
    Y,X,D=allg(n)
    for lab,l in [(('f',0,n-1),-3),((0,n,1),-2),((1,n,1),-1)]:
        T=Y[D.index(lab)]
        p=Poly(n,4)
        v=Mraw({X[i]:int(j) for i,j in enumerate(T) if j},p.cols,n)
        Q=p.join([t*s for t,s in zip(v,p.scales)])
        ratios={Q0 for c,t in zip(Q,Z[l]) if t for Q0 in [Qfrac(c,t)]}
        assert all(t or not c for c,t in zip(Q,Z[l]))
        print(lab,'ratio',ratios,flush=True)
    print('g',comb(6*n-7,n-5),'gen',[Qfrac(fac(n)*fac(P),fac(n+3)*fac(P-j)*fac(j+2)) for j in (n-5,n-6)])
    U=[int(matrix(Z[I+[i],:24]).det()) for i in (-3,-2,-1)]
    print('rel',prim(U),flush=True)
    return Z,I,J
from fractions import Fraction as Qfrac
if __name__=='__main__':pilot(*map(int,sys.argv[1:]))
