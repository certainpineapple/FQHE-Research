"""JK14 (sufficiency). Independent finite arithmetic. No imported source scripts or data.
Use the supplied FLINT binary only. All arithmetic is integer except named Fp ranks.
Run with python -B -u -X utf8 independent.py. One thread."""
import sys
from pathlib import Path
from math import comb, factorial
from functools import cache
from itertools import combinations
from random import Random
import flint
from flint import fmpz_mat as ZZ, nmod_mat as F
flint.ctx.threads=1
p=65521
assert __debug__ and all(p%i for i in range(2,257))
def s(k):
    return comb(k,2)+sum(h for h,r in sorted((a-r,r) for r in range(3) for a in range(k+1))[:k])
@cache
def tags(k,e):
    # Choose occupied monomial powers independently by derivative order.
    # At fixed counts (u,v,w), minimal choices are consecutive integers.
    wanted=s(k)+e-comb(k,2)
    def nondec(n,t,b=0):
        if not n:
            if t==0: yield ()
            return
        for i in range(b,t//n+1):
            for rest in nondec(n-1,t-i,i):
                yield (i,)+rest
    def groups(counts,e,r=0):
        if r==3:
            if not e:yield ()
            return
        for q in range(e+1):
            for a in nondec(counts[r],q):
                for seq in groups(counts,e-q,r+1):
                    yield tuple((i+t-r,r) for i,t in enumerate(a))+seq
    vals=[]
    for u in range(k+1):
        for v in range(k+1-u):
            b=(u,v,k-u-v)
            d=wanted-sum(comb(num,2)-r*num for r,num in enumerate(b))
            if d>=0: vals.extend(tuple(sorted(t)) for t in groups(b,d))
    return tuple(sorted(vals))
def ev(k,e,roots,mod=True):
    # Ascending coefficients. Divide each differentiated, shifted column by f.
    assert len(roots)==k
    f=[1]
    for x in roots:
        f=[a-x*b for a,b in zip([0]+f,f+[0])]
    def column(h,r):
        g=[0]*(h+r)+[comb(i,r+1)*f[i] for i in range(r+1,k+1)]
        g += [0]*max(0,k-len(g))
        for a in range(len(g)-1,k-1,-1):
            c=g[a]
            for i,u in enumerate(f):g[a-k+i]-=c*u
        return [v%p if mod else v for v in g[:k]]
    L=tags(k,e)
    C={t:column(*t) for t in set().union(*L)}
    def det(T):
        M=[C[t] for t in T]
        return int((F(M,p) if mod else ZZ(M)).det())
    return [det(t) for t in L]
@cache
def lag(bound,a):
    # Integer numerator for [y^a] using 0..bound with denominator bound!
    weights=[]
    for j in range(bound+1):
        g=[1]
        for i in range(bound+1):
            if i!=j:g=[x-i*y for x,y in zip([0]+g,g+[0])]
        weights.append((-1)**(bound-j)*comb(bound,j)*g[a])
    return weights
def read(k,e,X,bound,a,mod=True):
    S=[0]*len(tags(k,e))
    for j,c in enumerate(lag(bound,a)):
        if c:S=[x+c*y for x,y in zip(S,ev(k,e,list(X)+[j],mod))]
    return [x*pow(factorial(bound),-1,p)%p if mod else x//factorial(bound) for x in S]
def selector():
    A=[]; B=[]
    for i in range(40):
        x=[]; r=109+397*i
        for j in range(9):
            r=r*16807%2147483647
            x.append(r%p)
        A.append(read(10,2,x,13,8,False))
        @cache
        def m(I,d):
            if not d:return 1
            if len(I)<2*d:return 0
            return (m(I[1:],d)+sum(pow(I[0]-I[j],12,p)*m(I[1:j]+I[j+1:],d-1) for j in range(1,len(I))))%p
        B.append(comb(12,8)*sum(x[j]**4*m(tuple(x[:j]+x[j+1:]),3) for j in range(9))%p)
    D=ZZ(A); det=int(F(ZZ([v[:39] for v in A[:39]]),p).det())
    assert len(A[0])==42 and D.rank()==39 and det
    # Eliminate a_0..a_38, retaining a_39=1.
    W=F(ZZ([v[:39] for v in A[:39]]),p)
    tail=F(ZZ([A[-1][:39]]),p)
    V=[-int(c)%p for c in (tail*W.inv()).tolist()[0]]+[1]
    assert not any((F([V],p)*F(D,p)).tolist()[0])
    z=sum(a*b for a,b in zip(V,B))%p; assert z==8328
    print('selector integer 40 x 42 rank 39; leading det mod p',det,'matching',z)
def merged():
    rand=Random(3072026)
    for k,j,e,d in [(9,1,0,1),(11,2,0,3),(11,2,1,12),(12,2,0,1),(12,2,1,9)]:
        X=[]
        for _ in range(2*d+3):
            y=rand.sample(range(1,p),k-2*j)
            X.append(ev(k,e,y[j:]+3*y[:j]))
        assert len(X[0])==F(X,p).rank()==d
        print('direct full column rank mod p after E',j,'on',k,e,d)
    for e in (0,1):
        A=[]
        for a in range(9,10+e):
            for i in range(15):
                A.append(read(9,e,rand.sample(range(21,p),8),9+e,a))
        assert F(A,p).rank()==(1,8)[e]
        print('nine-body excessive rank mod p',e,(1,8)[e])
    for y,z,c in [(1,2,[-486,-1215,-2187]),(1,-1,[0,0,0])]:
        q=ev(7,0,[0]+[y]*3+[z]*3,False)
        den=(y-z)**12*(y*z)**4
        assert q==[den*v for v in c]
        print('seven pole coefficient at',y,z,c)
def sign(T):
    return (-1)**sum(x>y for x,y in combinations(T,2))
def matrix(k,e,rm,shift):
    # Directly collect only losses zero and one in report (8) or the
    # corresponding last-electron formula. No general deletion recurrence.
    out={t:i for i,t in enumerate(tags(k-rm,e))}
    src=tags(k,e)
    M=[[0]*len(src) for t in out]
    for j,T in enumerate(src):
        def put(U,c):
            if c and len(U)==len(set(U)):
                M[out[tuple(sorted(U))]][j]+=c*sign(U)
        for I in combinations(range(k),rm):
            loss=sum(T[i][0] for i in I)-(k-6 if rm==3 else k//3-2)
            if loss<0:continue
            assert loss<=e
            U=tuple(t for i,t in enumerate(T) if i not in I)
            if rm==1:
                r=T[I[0]][1]; a=k+3*shift
                c=comb(a-1,r);v=-comb(a-2,r)
            else:
                def W(u):
                    A=[]
                    for i in I:
                        h,r=T[i];a=h+r+shift
                        A.append([[0,0,3],[0,3,3*a],[1,a,comb(a,2)+2*a*u]][r])
                    return int(ZZ(A).det())
                c=W(k-3+3*shift); v=W(k-2+3*shift)
                # [G/Y^(k-3)]^(3-4) produces +p1, hence c+c'=W(u+1).
            sg=(-1)**(sum(I)+comb(rm,2))
            if not loss:put(U,sg*c);continue
            for i,(h,r) in enumerate(U):
                put(U[:i]+((h+1,r),)+U[i+1:],sg*v)
                if r:put(U[:i]+((h+1,r-1),)+U[i+1:],-sg*rm*c)
    return ZZ(M)
def transfer():
    for k,e,d,det in [(14,0,3,729),(14,1,12,282429536481),(15,0,1,-9),(15,1,9,-387420489)]:
        for a in range(3*d+1):
            M=matrix(k,e,3,a)
            assert M.det()==det and M.ncols()==d
            if a<=2:assert M*(-1)**a==matrix(k+3*a,e,3,0)
        print('Gamma exact k,e,d, interpolation nodes, determinant',k,e,d,3*d+1,det)
    h=[]
    for a in range(17):
        n=4+a
        M=matrix(12,1,1,a)
        if a<=2:assert M*(-1)**a==matrix(12+3*a,1,1,0)
        d=int(ZZ([v[:8] for v in M.tolist()[:8]]).det())
        assert 2*d==(3*n-2)*(27*n**3-27*n**2+24*n-8)
        assert matrix(12,0,1,a)[2,0]==-1
        h.append(d)
    C=[]
    while h:
        C.append(h[0]);h=[b-a for a,b in zip(h,h[1:])]
    print('cap polynomial Newton coefficients from 17 exact points',C)
    assert C==[6920,11358,10332,4941,972]+[0]*12
def budgets():
    A=40
    for k,b in [(8,29),(7,20),(6,13),(5,7),(4,2)]:
        c=A+1-b
        m=(12-k)*c-12*k+2*b
        assert m>0 and 3*c>=4*k
        print('subgroup',k,'through',b,'excess at n=4',m,'slope',3*c-4*k)
        A=b
    for k,b,u in [(6,13,20),(5,7,13),(6,14,21),(5,8,14),(4,3,8),(3,-1,3),(2,-1,1),(1,-2,-1)]:
        # U_k(b) <= u for all m>=3 by affine strict inequality.
        v=u+1-b
        assert 3*v>=4*k and v*(9-k)>8*k-2*b
        print('U',k,b,'<=',u)
if __name__=='__main__':
    print('integer determinants + modular lower bounds over',p,flint.__version__)
    budgets();merged();transfer();selector()
    print('PASS independent checks')
