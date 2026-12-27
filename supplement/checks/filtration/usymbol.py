"""Polarized two-jet T identities. A,B are survivor polynomials in the two
right colours. Leave the high free factor and the high t multiplier symbolic."""
from universal import *
from math import comb
def con(a,b,limit=8):
    out=[0]*(limit+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b[:limit+1-i]):out[i+j]+=int(x)*int(y)
    return tuple(out)
@cache
def raw_Q(k,I):
    # coefficients of the unbroken A,B sectors, before inserting W(z)
    T=defaultdict(int)
    h=hval(k);r=sft(I)
    for s in range(r,min(h+r-compact(k-1),r+5)+1):
        for H in monomial_basis(2,s-compact(2)):
            if not (x:=pairpart(I,H)):continue
            for d in range(compact(k-1),h+r-s+1):
                for Y in monomial_basis(k-1,d-compact(k-1)):
                    for w in range(2*k-1):
                        v=h+r-d-s-2*(k-1)+w
                        if v<0:continue
                        y=Ypart(k,Y,(),w).get(v+s-r,0)
                        if y:T[H,Y,w,v]+=x*y
    return tidy(T)
def qrow(h,off,b,F,seq):
    d,der=dec(h)
    r=d+b-off
    if not 0<=r<len(seq):return 0
    a=(1 if b else -1) if der else (d+1 if b else F+1-d)
    return a*int(seq[r])
def uv(k,ha):
    return [(i,b) for b,j in enumerate((ha,k+2-ha)) for i in range(j)]
@cache
def red_Q(k,ha,A,B,F):
    X=(A,B)
    W=con(con(A,B),con(A,B))
    V=(con(A,W),con(B,W))
    rows=uv(k,ha)
    @cache
    def val(h,mark):
        return tuple(qrow(h,i,b,F,(X if mark else V)[b]) for i,b in rows)
    @cache
    def det(H,Y):
        L=tuple(val(h,True) for h in H)+tuple(val(h,False) for h in Y)
        if any(not any(z) for z in L):return ()
        out=[]
        for i in range(len(rows)):
            d=int(fmpz_mat([z[:i]+z[i+1:] for z in L]).det())
            if d:out.append((*rows[i],d*(-1)**i))
        return tuple(out)
    out={}
    for t in (1,0,-1):
        for I in ipairs(t):
            R=defaultdict(int)
            for (H,Y,w,r),v in raw_Q(k,I).items():
                for a,b,d in det(H,Y):R[a,b,w,r]+=v*d
            out[I]=tidy(R)
    return out
def amp(k,ha,A,B,F,X):
    a=red_Q(k,ha,A,B,F)
    T=defaultdict(lambda:[0]*len(X))
    for col,(I,j,h) in enumerate(X):
        i,l=dec(h)
        for (off,b,w,r),v in a[I].items():
            for p in range(r+1):
                # label shifted by p, input for W shifted by r-p-w
                fc=(1 if b else -1) if l else (i+p+1 if b else F+1-i-p)
                c=v*fc*comb(i+l+p,p)*comb(j+r-p,r-p)
                if c:T[b,i+p+b-off,j+r-p-w][col]+=c
    return {s:v for s,v in T.items() if any(v)}
def fullX(t,i,j,lo=3,hi=4,F=72,reps=2):
    X=unknowns(t,row(i,0),j)
    rng=np.random.default_rng(234)
    rows=[]
    for k in range(lo,hi+1):
        for rep in range(reps):
            A,B=[(1,)+tuple(map(int,z)) for z in rng.integers(-2,4,(2,8))]
            for ha in range(k+3):
                Q=amp(k,ha,A,B,F,X)
                rows.extend(Q.values())
    return X,np.array(rows,object)
def solve0(t,i,j,kmax=4,F=72,reps=2,debug=True):
    X,A=fullX(t,i,j,3,kmax,F,reps)
    K=nullrows(matrix(A))
    if debug:
        print('type',t,'i,j',i,j,'rows',len(A),'cols',len(X),'ker',len(K),flush=True)
        for v in K[:2]:print([(x,int(w)) for x,w in zip(X,v) if w])
    return X,K
def field(t,i,j):
    X,K=solve0(t,i,j,3,debug=False)
    name=(0,5 if t else 3)
    piv=[a for a,(I,y,h) in enumerate(X) if I==name or t and I==(0,3)]
    V=matrix(K[:,piv]).solve(matrix(K))
    return X,[[Q(int(x.numerator),int(x.denominator)) for x in r] for r in V.tolist()[:2]]
if __name__=='__main__':
    for k in (3,4):
        print('k',k,flush=True)
        for t in (-1,0,1):solve0(t,6,16,k)
