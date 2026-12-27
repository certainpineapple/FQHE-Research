"""Compare Z1 with the actual all-local W, including cases where a graph
over the paired image would have the same character.  Exact rationals."""
from small import *
from penalty import sg
from pathlib import Path
import json
from math import prod
from flint import fmpq_mat,fmpq
def add(*rows):return [sum(a) for a in zip(*rows)]
def mul(x,y):
    a,b,c,d=x
    A,B,C,D=y
    return [a*A,a*B+b*A,a*C+c*A,a*D+b*C+c*B+d*A]
def scal(t,x):return [y*t for y in x]
U=[1,0,0,0]
A=[0,1,0,0]
B=[0,0,1,0]
E=[A,B]
def ddet(M,j):
    V=[fmpq_mat([list(row) for row in zip(*C)]) for C in zip(*M)]
    V0=V[0]
    a=V0.det()
    if not j:return [a,0,0,0]
    n=len(M)
    if a:
        inv=V0.inv()
        def tr(X):return sum(X[i,i] for i in range(n))
        L=inv*V[1]
        b=tr(L)
        if j==1:return [a,a*b,0,0]
        R=inv*V[2]
        c=tr(R)
        return [a,a*b,a*c,a*(tr(inv*V[3])+b*c-tr(L*R))]
    # Expand singular constant part directly by multilinearity.
    D=[0]*4
    def dt(choices):
        W=[t[0] for t in M]
        for i,h in choices:W[i]=M[i][h]
        return fmpq_mat(W).det()
    for k in range(1,2**j):
        for i in range(n):
            if any(M[i][k]):D[k]+=dt([(i,k)])
    if j==2:
        for i in range(n):
            for r in range(n):
                if r!=i and any(M[i][1]) and any(M[r][2]):
                    D[3]+=dt([(i,1),(r,2)])
    return D
def orbitals(n,j):
    return [(l,i) for l in range(2) for i in range(n-j+2*l)]
def common(n,j,w,x):
    """Arguments a,b,db are the A,B,B' entries of a jet, nilpotent indices last."""
    m=n-1-j;P=4*n-2+j
    O=orbitals(n,j)
    base=[]
    for z in w+x:
        h=[]
        for l,i in O:
            if l==0:h.append((z**i,0,0))
            else:
                u=i*z**(i-1) if i else 0
                h.append((-(P)*u,(m+2)*z**i,(m+2)*u))
        base.append(h)
    return base
def columns(n,w,x,t):
    j=len(t)
    base=common(n,j,w,x)
    S=[]
    for z,rows in zip(w+x,base):
        q=U;dq=[0]*4
        for v,h in zip(t,E):
            y=add(scal(z-v,U),scal(2,h))
            dq=add(mul(dq,y),q)
            q=mul(q,y)
        g=[]
        for i in range(j):
            r=fmpq(1,z-t[i])
            if j==1:qi=U;dqi=[0]*4
            else:
                y=1-i
                c=fmpq(1,t[i]-t[y])
                qi=scal(c,add(scal(z-t[y],U),scal(2,E[y])))
                dqi=scal(c,U)
            a=scal(r,add(qi,mul(E[i],dqi)))
            b=scal(r,mul(qi,E[i]))
            bp=scal(r,add(mul(dqi,E[i]),scal(-1,b)))
            g.append((a,b,bp))
        for a,b,bp in rows:
            g.append((add(scal(a,q),scal(b,dq)),scal(b,q),add(scal(bp,q),scal(b,dq))))
        if z in w:h=fmpq(0);hp=fmpq(1,2)
        else:
            h=sum(fmpq(4,z-s) for s in w)+sum(fmpq(2,z-s) for s in x if z!=s)
            hp=fmpq(0)
        S.append([[add(a,scal(h,b),scal(hp,bp)) for a,b,bp in g],[b for a,b,bp in g]])
    return S
def match(X):
    if not X:yield (),1;return
    for rem,c in match(X[1:]):yield rem,c
    for i in range(1,len(X)):
        for rem,c in match(X[1:i]+X[i+1:]):
            yield (X[0],X[i])+rem,c*fmpq(2,(X[0]-X[i])**2)
def values(n,w,x,t,Hs):
    j=len(t);k=len(w)
    S=columns(n,w,x,t)
    dc=defaultdict(int)
    for hits,c in match(tuple(x)):dc[tuple(sorted(hits))]+=c
    zeta=U
    if j==2:
        d=t[0]-t[1]
        zeta=[1,fmpq(-1,d),fmpq(1,d),fmpq(1,d*d)]
    tot=[0]*len(Hs)
    for hits,c in dc.items():
        D=[v for ab in S[:k] for v in ab]+[h[int(v in hits)] for v,h in zip(x,S[k:])]
        rows=[list(zip(*row)) for row in zip(*D)]
        for u,H in enumerate(Hs):
            I=[i for i in range(len(rows)-j) if i not in H]
            M=[*rows[:j]]+[rows[j+i] for i in I]
            f=mul(ddet(M,j),zeta)[(1<<j)-1]
            tot[u]+=c*sg(H+tuple(I))*f
    return tot
@cache
def invgrid(n,start=1):
    return fmpq_mat([[x**k for k in range(n)] for x in range(start,n+start)]).inv()
def van(v):return prod(z-y for y,z in combinations(v,2))
def wrow(n,L,w,x):
    """Value and total translation derivative on W[M=L]."""
    C=orbitals(n,0)
    Y=orbitals(n,1)
    def d(O,h):return O[h][1]-O[h][0]
    Id=[h for h in combinations(range(len(C)),2) if sum(d(C,u) for u in h)==n-1+L]
    I1=[i for i in range(len(Y)) if 0<=n-3+L-d(Y,i)<=n-4]
    dv=[]
    for h in Id:
        a=[]
        for r,i in enumerate(h):
            if i+1<len(C) and C[i+1][0]==C[i][0] and i+1 not in h:
                a.append((h[:r]+(i+1,)+h[r+1:],-C[i+1][1]))
        dv.append(a)
    J=sorted(set(u for row in dv for u,v in row))
    cb=dict(zip(J,values(n,w,x,(),J)))
    v=values(n,w,x,(),Id)
    v1=[sum(cb[u]*b for u,b in row) for row in dv]
    # t is negative, interpolate after multiplying by (-1)^k in each power
    H=[(i,) for i in range(len(Y))]
    M=invgrid(2*n+1)*fmpq_mat([values(n,w,x,(-i,),H) for i in range(1,2*n+2)])
    for i in I1:
        ell=n-3+L-d(Y,i)
        v.append(M[ell,i]*(-1)**ell)
        a=(ell+1)*M[ell+1,i]
        if i+1<len(Y) and Y[i][0]==Y[i+1][0]:a-=Y[i+1][1]*M[ell,i+1]
        v1.append(a*(-1)**ell)
    # multiply the two-pole family by (t-u)^4, homogeneous shift n-1
    ell=n-1+L
    Z=[]
    for r in range(2,ell+4):
        M=invgrid(2*n+1)*fmpq_mat([[values(n,w,x,(-i,-i*r),[()])[0]*(i-i*r)**4] for i in range(1,2*n+2)])
        Z.append([M[ell,0]*(-1)**ell,M[ell+1,0]*(-1)**(ell+1)])
    X=invgrid(ell+2,2)*fmpq_mat(Z)
    assert X[ell+1,0]==0
    for i in range(ell+1):
        v.append(X[i,0])
        v1.append(-((ell+1-i)*X[i,1]+(i+1)*X[i+1,1]))
    fac=4**len(w)*van(w)**8*van(x)**2*prod((t-r)**4 for t in x for r in w)
    return [fmpq(z)*fac for z in v], [fmpq(z)*fac for z in v1]
def test(n,L):
    t=monotonic()
    rec=json.loads(Path(f'cert/small_{n}_{L}.json').read_text())
    Wdim=sum(spin0(n,l) for l in range(L,n+1))
    z=spin0(n,L)
    X=[];D=[]
    xy=rec['ordered_probes'][:]
    gen=random.Random(882+n)
    ranks=(0,0)
    for i in range(Wdim+12):
        if i>=len(xy):
            a=gen.sample(range(1,2*n+9),n+1)
            xy.append([a[:n-1],a[n-1:]])
        w,x=xy[i]
        a,b=wrow(n,L,w,x)
        X.append(a);D.append(b)
        def r(A):return fmpq_mat(A).numer_denom()[0].rank()
        ranks=r(X+D),r(D)
        print('n L',n,L,'sample',i,'ranks',ranks,'expected',Wdim,Wdim-z,'t',round(monotonic()-t,2),flush=True)
        assert ranks[0]<=Wdim and ranks[1]<=Wdim-z
        if ranks==(Wdim,Wdim-z) and i+1>=len(rec['ordered_probes']):break
    assert ranks==(Wdim,Wdim-z)
    K=nullrows(fmpq_mat(D).numer_denom()[0])
    m1=rec['dim_Z']
    B=fmpq_mat(X[:m1])*fmpq_mat(K.T.tolist())
    assert B.numer_denom()[0].rank()==z
    s=Spin(n,L,low=0)
    T=np.vstack([sector(s,k) for k in CHANNELS])
    P=np.array([directZ(s,w,x) for w,x in xy[:m1]],object)
    C=matrix(P)*matrix(nullrows(matrix(T)).T)
    R=matrix(np.hstack((np.array(C.tolist(),object),np.array(B.numer_denom()[0].tolist(),object)))).rank()
    print('Z1',C.rank(),'W',z,'joint',R,'Z',m1,flush=True)
    out={'n':n,'L':L,'W_weight':Wdim,'rank_derivative':ranks[1],'W':z,'Z1':C.rank(),'W_plus_Z1':R,'Z':m1,'points':xy}
    Path('cert',f'literal_{n}_{L}.json').write_text(json.dumps(out,indent=1),encoding='utf8')
if __name__=='__main__':test(*map(int,sys.argv[1:]))
