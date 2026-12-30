"""Cauchy templates in the finite obstruction degrees. Exact rational certificates."""
from pair_all_gb import *
from fractions import Fraction
from math import comb,prod
N=int(sys.argv[1]) if __name__=="__main__" else 9
one=ring(N).constant(1)
zero=one*0
full=(1<<N)-1
# f(z)=sum c[j]*z^j, e1=0
c=[zero if N-j==1 else (-1)**(N-j)*vars0(N)[N-j] for j in range(N+1)]
def update(B,i,v):
    if not v:return
    if i in B:B[i].iadd(v)
    else:B[i]=v
def sgn(a,b):
    v=0
    while b:
        d=b&-b
        v+=(a>>d.bit_length()).bit_count()
        b-=d
    return (-1)**v
def mul(A,B):
    V={}
    for i,f in A.items():
        for j,g in B.items():
            if not i&j:update(V,i|j,sgn(i,j)*(f*g))
    return V
def whole(A,B):
    w=ring(N).constant(0)
    for i,f in A.items():
        j=full^i
        if j in B:w.iadd(sgn(i,j)*(f*B[j]))
    return w
# exterior vectors with powers of w as second index
def combine(A,B):
    out={}
    for (i,a),f in A.items():
        for (j,b),g in B.items():
            if not i&j:update(out,(i|j,a+b),sgn(i,j)*(f*g))
    return out
card={(1<<i,j-i-1):c[j] for i in range(N) for j in range(i+1,N+1) if c[j]}
der={(1<<i,j-i-2):c[j]*(i+1) for i in range(N) for j in range(i+2,N+1) if c[j]}
quot={(1<<i,j-i-2):c[j]*(j-i-1) for i in range(N) for j in range(i+2,N+1) if c[j]}
sec={(1<<i,j-i-3):c[j]*comb(j,2) for i in range(N) for j in range(i+3,N+1) if c[j]}
lin={(0,j-1):c[j]*j for j in range(1,N+1) if c[j]}
two={(0,j-2):-c[j]*comb(j,2) for j in range(2,N+1) if c[j]}
secnum=combine(sec,lin)
for key,v in combine(quot,two).items():update(secnum,key,v)
@cache
def tracepow(d):
    # sum w^d / f'(w)
    if d<N:return one if d==N-1 else zero
    return -sum(c[j]*tracepow(d-N+j) for j in range(N))
@cache
def vectors0(mask):
    ans=card
    if mask[0]:ans=combine(ans,der)
    return combine(ans,secnum if mask[1] else lin)
@cache
def block(mask,n):
    out={}
    for (i,d),v in vectors0(mask).items():
        h=tracepow(d+n)
        if h:update(out,i,v*h)
    return out
@cache
def double(mask,a,b):
    ans={}
    for i in range(10):
        r=(-1)**i*comb(9,i)
        for j,v in mul(block(mask[:2],i+a),block(mask[2:],9-i+b)).items():
            update(ans,j,r*v)
    return ans
def trial(mask,T,e):
    L=block(mask,e[0]) if len(e)==1 else double(mask,*e)
    return whole(wedge(N,T,True),L)
def direct(Z,mask,T,e):
    # Evaluate Delta * sum over ordered choices of marked electrons, before wedging
    h=len(e);v=prod(y-x for x,y in combinations(Z,2))
    D=[sum(Fraction(1,x-y) for y in Z if x!=y) for x in Z]
    ans=fmpq_mat([[0]])[0,0]
    for I in permutations(range(N),h):
        W=[Z[i] for i in I];L=[i for i in range(N) if i not in I]
        z=v*sign(I+tuple(L))*prod(y-x for x,y in combinations(W,2))**9
        A=[]
        for i in L:
            x=Z[i]
            row=[x**(a+t)*(D[i] if t else 1) for a,t in T]
            row+=[(D[i] if s%2 else 1)*Fraction(1,x-W[s//2]) for s,b in enumerate(mask) if b]
            A.append([str(x) for x in row])
        ans+=z*fmpq_mat(A).det()*prod(x**i for x,i in zip(W,e))
    # columns are [ordinary,card(w),C(w),card(v),C(v)].
    return ans*(-1)**(comb(N,2)+h*len(T)+(sum(mask[:2]) if h==2 else 0))
def checkvalues(J,F):
    Z=tuple(range(1,N)) + (-N*(N-1)//2,)
    assert sum(Z)==0
    E=[(-1)**(i+1)*int(a) for i,a in enumerate(roots(Z)[1:])]
    for h,f in zip(J,F):
        assert f(*E)==direct(Z,*h),(h,f(*E),direct(Z,*h))

def roots(Z):
    u=[1]
    for x in Z:
        u.append(0)
        for j in range(len(u)-1,0,-1):u[j]-=x*u[j-1]
    return u


def patterns(h,t):
    for mask in product((0,1),repeat=2*h):
        k=N-h-sum(mask)
        if k<0:continue
        d=t-comb(N,2)-9*comb(h,2)+sum((1+i%2)*j for i,j in enumerate(mask))
        for n in range(d+2):
            for T in choices(k,d-n,1):
                for e in ([(n,)] if h==1 else [(a,n-a) for a in range(n+1)]):
                    if h==1 or (mask[:2],e[0])<=(mask[2:],e[1]):yield mask,T,e
def run(mode):
    assert __debug__ and mode=="exact" and 6<=N<=9
    D=matrix0(N,gen(N))
    G,_=gb0(N,D)
    for d in range(comb(N,2)-4,N*(N-4)+1):
        J=list(patterns(1,d))+list(patterns(2,d))
        if not J:continue
        V=shadows(N,G,d)
        U=sorted(V,key=lambda a:(sum(a),a))
        E=list(exps(N,d,None));Z=[m for m in E if m not in V]

        mons=U+Z;idx={m:i for i,m in enumerate(mons)}
        def mat(L):
            A=fmpz_mat(len(L),len(mons))
            for i,f in enumerate(L):
                for v,c in f.terms():A[i,idx[v]]=c
            return A
        Q=mat([V[m] for m in U])
        X,g=fmpz_mat([[Q[i,j] for j in range(len(U))] for i in range(len(U))]).inv().numer_denom()
        log('start',N,d,len(U),len(Z),len(J))
        seen=set()
        for i in range(0,len(J),64):
            C=J[i:i+64]
            F=[trial(*v) for v in C]
            for pattern,f in zip(C,F):
                if pattern[0] not in seen:
                    checkvalues([pattern],[f])
                    seen.add(pattern[0])
            B=mat(F)
            L=fmpz_mat([[B[i,j] for j in range(len(U))] for i in range(len(F))])
            assert (L*X)*Q==g*B
        log(mode,'passed',N,d,len(list(patterns(1,d))),len(list(patterns(2,d))))
        wedge.cache_clear()
if __name__=='__main__':run(sys.argv[2])
