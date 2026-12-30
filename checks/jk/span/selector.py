"""Physical sphere projections and multiplicity tests at N=9 and at the six-body edge."""
from columns import *
from itertools import product
from math import gcd
assert __debug__
def weight(B,h,r,t):
    def w(b):
        x=b+h
        return prod(x+j for j in range(1,r+1))*prod(B-x+j for j in range(1,3-r))
    return sum((-1)**(t-b)*comb(t,b)*w(b) for b in range(t+1))
def sphere9(side):
    B=16 if side==0 else 8
    V={():1}
    for h,r in sorted((a-r,r) for a in range(3) for r in range(3)):
        A={}
        for tag,c in V.items():
            for t in range(3):
                v=weight(B,h,r,t)
                if not v:continue
                assert h+t>=0
                s=tag+((h,t),)
                if len(set(s))==len(s):add(A,tuple(sorted(s)),sgn(s)*v*c)
        V=A
    u=[V.get(t,0) for t in labels(9,1)]
    m=gcd(*u)
    assert m and len(V)==sum(x!=0 for x in u)
    return fmpz_mat([[x//m] for x in u])
@cache
def coefficient(powers,side):
    k=len(powers);e=sum(powers)-base(k)
    if e<0 or powers[0]<0:return fmpz_mat(1,len(labels(k,e)))
    if k==1:return fmpz_mat([[int(t[0][1]==0) for t in labels(1,e)]])
    l=sum(powers[:-1])-base(k-1)
    if l<0:return fmpz_mat(1,len(labels(k,e)))
    return coefficient(powers[:-1],side)*lin(k,e,l,*families[side])
def first():
    U=[(0,0,0,2,4,5),(0,0,0,3,3,5)]
    M=fmpz_mat([[coefficient(p,i)[0,0] for i in range(3)] for p in U])
    print("six-body quotient",U,M.tolist())
    print("minors",*[sub(M,None,S).det() for S in combinations(range(3),2)])
    assert all(sub(M,None,S).det() for S in combinations(range(3),2))
    assert joint(6,0,0).nrows()==2
def parts(k,d,cap,a=0):
    if k==0:
        if d==0:yield ()
        return
    for i in range(max(a,d-(k-1)*cap),min(cap,d//k)+1):
        for t in parts(k-1,d-i,cap,i):yield (i,)+t
def descent(k,d,F):
    # Spherical lowering operator sum(F*x - x^2 d/dx) on symmetric polynomials.
    src=list(parts(k,d-1,F));dest=list(parts(k,d,F))
    M=fmpz_mat(len(dest),len(src))
    for i,u in enumerate(dest):
        for j,v in enumerate(u):
            if v:
                k0=src.index(tuple(sorted(u[:j]+(v-1,)+u[j+1:])))
                M[i,k0]+=F-v+1
    return M
def outer(k,d):
    M=comb(k,2)+d
    b=9-k
    F=17-k
    V=[sphere9(i) for i in range(3)]
    xs=list(parts(k,d,F))
    yd=(17-b)*b-72+M+comb(b,2)
    ys=list(parts(b,yd,17-b))
    print("probe",k,M,"d",d,"yd",yd,"rows",len(xs),"cols",len(ys),flush=True)
    N=descent(k,d,F)
    A=[fmpz_mat(len(xs),len(ys)) for _ in V]
    # z_out=1/y. Expand prod(1-x_i*y_j) in labelled monomials.
    edges=list(product(range(k),range(b)))
    for l in range(min(yd,d-base(k))+1):
        for T in combinations(edges,l):
            u=[0]*k;v=[0]*b
            for i,j in T:u[i]+=1;v[j]+=1
            for j,p in enumerate(ys):
                y=tuple(8-x+w for x,w in zip(p,v))
                if max(y)>8 or min(y)<0:continue
                for i,q in enumerate(xs):
                    x=tuple(x-w for x,w in zip(q,u))
                    if min(x)<0:continue
                    arg=tuple(sorted(x+y))
                    for side in range(3):A[side][i,j]+=(-1)**l*(coefficient(arg,side)*V[side])[0,0]
    dims=[joined([N,m]).rank()-N.rank() for m in A]
    print("K rank",N.rank(),"HW image ranks",*dims)
    assert N.rank()==13 and dims==[2,2,2]
    for t,M0 in enumerate(A):
        B=joined([N,M0])
        K,r=B.transpose().nullspace()
        K=sub(K,None,range(r)).transpose()
        assert (K*B).is_zero()
        # Find an integer linear combination of the null rows realizing rank two.
        found=False
        for i in range(r):
            for j in range(i,r):
                for a in (0,1,-1):
                    s=fmpz_mat([[int(i==w)+a*int(j==w) for w in range(r)]])
                    v=s*K
                    g=gcd(*[int(b1) for b1 in v.entries()])
                    if not g:continue
                    v=v/g
                    T=fmpz_mat([(v*m).tolist()[0] for i0,m in enumerate(A) if i0!=t])
                    h=pivots(T)
                    if len(h)==2:
                        assert (v*B).is_zero()
                        print("choose","DJH"[t],"row",v.tolist()[0],"ycols",[ys[a0] for a0 in h],"det mod",prime,int(sub(T,None,h).det())%prime,flush=True)
                        found=True
                        break
                if found:break
            if found:break
        assert found
if __name__=="__main__":
    first()
    print("N9 vectors",*[v for v in [sphere9(i).entries() for i in range(3)]])
    outer(5,8)
    print("PASS single multiplicity selectors")
