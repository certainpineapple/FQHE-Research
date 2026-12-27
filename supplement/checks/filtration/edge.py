"""South highest-power coefficients of one marked CF near a fixed northern contact.
Weight M=-(n-e); e=4+D. The first u slots are the *output* powers of the free CF.
A low ordinary label is the shift d multiplication or z^(d+1) partial, as in penalty.
This implementation uses labelled-hole coefficients (dual Hodge basis).
"""
from localM import *
from itertools import product
@cache
def shift(R):
    return sum((j-1)//2 for j in R)
@cache
def vholes(J):
    # all triples whose summed shifts are <=J
    return tuple(R for t in range(J+2) for R in monomial_basis(3,t))
@cache
def V(e,U):
    if U<0:return (),{}
    W=tuple((u,H) for u in range(U+1) for H in vholes(u+e-1))
    return W,{w:i for i,w in enumerate(W)}
def wt(e,u,H):
    return u+e-1-shift(H)
def theta(k):
    return sum(next(iter(CHANNELS[k])))-k*(k-1)-1
def cap(e,k):
    return theta(k)+e-compact(k+1)
def ordrow(h):
    d,b=decode(h)
    return d,1-b,b
@cache
def northA(k,A,lam):
    shifts=tuple(map(decode,A))
    tab=defaultdict(int)
    for q,w in CHANNELS[k].items():
        for i,u in enumerate(q):
            target=q[:i]+q[i+1:]
            acc=defaultdict(int)
            for a in permutations(target):
                J=tuple(y-d for y,(d,b) in zip(a,shifts))
                if min(J)<0:continue
                b=prod(x for x,(_,j) in zip(J,shifts) if j)
                if b:acc[tuple(sorted(J))]+=sg(a)*b
            j=k*(k-1)+shift(A)+u-sum(q)+sum(lam)
            if j<0:continue
            z=sum(c*northcoeff(tuple(sorted((j,)+a)),lam) for a,c in acc.items())
            if z:tab[u]+=z*w*(-1)**i
    return tidy(tab)
@cache
def southA(k,D,I,lam):
    assert D>=max(map(lambda j:(j-1)//2,I))+sum(lam)
    S=tuple(ordrow(t) for t in range(2*D+3) if t not in I)
    L=tuple(2*k-x for x in lam)+(2*k,)*(len(S)-len(lam))
    if len(L)>len(S):return {}
    # All exponents are present; multiply expects sorted equal entries together.
    return multiply(S,L)
@cache
def southprofiles(e,k):
    R=e+theta(k)-compact(k+2)
    if R<0:return ()
    D=cap(e,k)
    B=defaultdict(lambda:defaultdict(int))
    for h in range(R+1):
        for I in monomial_basis(k+2,h):
            for lam in parts(R-h,2*k,R-h):
                vals={}
                for H,A,sign in splitR(I,3):
                    for u,c in northA(k,A,lam).items():
                        assert wt(e,u,H)==k*(k-1)+shift(A)+u-sum(next(iter(CHANNELS[k])))+sum(lam)
                        vals[u,H]=sign*c*(-1)**sum(I)
                if not vals:continue
                for label,z in southA(k,D,I,lam).items():
                    for index,b in vals.items():
                        B[label][index]+=b*z
    return tuple(z for b in B.values() if (z:=tidy(b)))
def Tedge(e,U,kmax=6,prune=True):
    _,ix=V(e,U)
    for k in range(3,kmax+1):
        for T in southprofiles(e,k):
            if all(z in ix for z in T):
                yield {ix[z]:x for z,x in T.items()}
            else:
                assert prune
@cache
def drow(e,u,H):
    # pullback of a basis coefficient after applying L_+ once to the e block.
    # L_+ maps e -> e+1; (u,H) labels the destination.
    out=defaultdict(int)
    out[u+1,H]+=u+1
    j=wt(e+1,u,H)
    if j>0:out[u,H]-=j
    for i,h in enumerate(H):
        # dual action: hole h-2 -> hole h.
        if h>=2 and h-2 not in H:
            K=H[:i]+(h-2,)+H[i+1:]
            out[u,tuple(sorted(K))]-=(h//2)*sg(K)
    return tidy(out)
def Lplus(row,e):
    out=defaultdict(int)
    for (u,H),v in row.items():
        for t,c in drow(e,u,H).items():out[t]+=v*c
    return tidy(out)
def stepT(e,U,J,kmax=6):
    _,ix=V(e,U)
    for a in range(J+1):
        for k in range(3,kmax+1):
            for T in southprofiles(e+a,k):
                for h in range(a-1,-1,-1):
                    T=Lplus(T,e+h)
                if T and all(z in ix for z in T):
                    yield {ix[t]:v for t,v in T.items()}
def lower(e,U,n):
    P=4*n-2;F=5*n-3;m=n-1
    _,ix=V(e,U)
    for u,H in V(e-1,U)[0]:
        row=defaultdict(int)
        if u:row[ix[u-1,H]]+=F-u+1
        row[ix[u,H]]-=P-wt(e-1,u,H)
        for i,h in enumerate(H):
            # dual transpose of ordinary L_- on low monomial rows.
            d,b=decode(h)
            S=[(h+2,m+b-d)]
            if b:S.append((h+1,-P))
            for a,t in S:
                if a in H:continue
                J=H[:i]+(a,)+H[i+1:]
                row[ix[u,tuple(sorted(J))]]-=t*sg(J)
        yield tidy(row)
def diag(u,R):
    P=defaultdict(int)
    for (t,x,y),v in Jformal(R).items():
        if t==1-u:P[x,y]+=(1-2*u)*v
        if t==0 and x==1:
            P[u,y]+=v;P[y,u]-=v
    a=sum(v*comb(6-x,2) for (x,y),v in P.items() if x<=4)
    b=sum(v*y for (x,y),v in P.items())
    return 7*(8*a+7*b)
def read4(u,R,v):
    # 80 times the actual corrected functional.
    return 20*read(u,R,v)+(diag(u,R)*v.get(0,0) if u+shift(R)==6 else 0)
def R3(H,s2):
    # columns: 0,1,2,3,4,6 - (s2/2)*5. s2=2 P_eff=7n-2.
    if H[-1]>6 or (5 in H and 6 in H):return ()
    if H[-1]==5:
        rows=tuple(i for i in range(7) if i!=6 and i not in H)
        return ((rows,-s2*sg(H+rows)),)
    if H[-1]==6:
        rows=tuple(i for i in range(5) if i not in H)
        return ((rows,2*sg(H+rows)),)
    rows=tuple(i for i in range(5) if i not in H)
    return ((rows+(6,),2*sg(H+rows+(6,))),(rows+(5,),-s2*sg(H+rows+(5,))))
@cache
def three_out(R,j):
    Y=defaultdict(int)
    if not 0<=j<=6:return {}
    rows=tuple(map(ordrow,R))
    for lam in product(range(3),repeat=3):
        if sum(lam)+j!=6:continue
        z=prod((1,-2,1)[d] for d in lam)
        for a in product(*(tuple(rowterms(row,d)) for row,d in zip(rows,lam))):
            T,b=zip(*a)
            if len(set(T))<3:continue
            Y[tuple(sorted(T))]+=sg(T)*z*prod(b)
    return tidy(Y)
def leaf(e,v,s2):
    # q=16-e. only u<=11-e in the surviving 4-coordinate image
    T={}
    for u in range(12-e):
        for H in combinations(range(7),3):
            j=wt(e,u,H)
            if not 0<=j<=6:continue
            c=0
            for S,z in R3(H,s2):
                for R,b in three_out(S,j).items():
                    assert 6+u+shift(R)==16-e
                    c+=read4(u,R,v)*b*z
            if c:T[u,H]=c
    return T

def HWv(L,D,j):
    out=defaultdict(int)
    for a in range(j+1):
        z=comb(L,a)*comb(L,j-a)
        for t in range(D+1):
            out[a+t]+=z*(-1)**t*comb(D,t)
    return tidy(out)
def invariant(e,n,U):
    L=n-e;D=e-4
    xx=min(11-e,2*L)
    _,ix=V(e,U)
    rem=defaultdict(int)
    for a in range(xx+1):
        test=HWv(L,D,a)
        T=leaf(e+a,test,7*n-2)
        for l in range(a-1,-1,-1):T=Lplus(T,e+l)
        den=fall(2*L,xx)//fall(2*L,a)
        for y,c in T.items():
            rem[ix[y]]+=(-1)**a*den*c
    return tidy(rem)
class Elim:
    def __init__(self,q=65521):
        self.q=q
        self.pivots={}
    def add(self,T):
        v=T.copy()
        mod=self.q
        while v:
            k=max(v)
            x=v[k]%mod
            if not x:
                del v[k];continue
            if k not in self.pivots:
                h=pow(x,-1,mod)
                self.pivots[k]={i:z*h%mod for i,z in v.items() if z%mod}
                return True
            for i,z in self.pivots[k].items():v[i]=v.get(i,0)-x*z
        return False
    def inc(self,rows):return sum(self.add(R) for R in rows)
    def rank(self):return len(self.pivots)
def test(e,U,n=43,maxJ=None,kmax=6,q=65521):
    t=monotonic()
    a=Elim(q)
    print('e,U,n',e,U,n,'size',len(V(e,U)[0]),'low',a.inc(lower(e,U,n)),flush=True)
    x=invariant(e,n,U)
    print('x size',len(x),'J top',maxJ,flush=True)
    for j in range(maxJ+1):
        b=a.inc(stepT(e,U,j,kmax))
        y=Elim(q);y.pivots=a.pivots.copy()
        print('J',j,'added',b,'null',len(V(e,U)[0])-a.rank(),'read +',int(y.add(x)),'time',round(monotonic()-t,2),flush=True)
        if y.rank()==a.rank():break
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:test(*args)
    else:
        for e in (10,8,6,4):
            test(e,max(8,14-e),43,14-e,5)
