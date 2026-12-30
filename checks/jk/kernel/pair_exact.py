"""Exact rational inclusion for the Cauchy columns. Centered elementary-symmetric polynomials."""
from pair_local import *
from fractions import Fraction
from math import comb,prod
N=9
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
    return whole(wedge(9,T,True),L)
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
    Z=(-12,-9,-6,-2,0,1,5,8,15)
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
def run():
    assert __debug__
    for t in range(36,42):
        J=list(patterns(1,t))+list(patterns(2,t))
        F=[trial(*j) for j in J]
        assert all(all(sum((i+1)*a for i,a in enumerate(M))==t for M in f.monoms()) for f in F)
        checkvalues(J,F)
        log('degree, 1 marked, 2 marked, ordinary-value checks',t,len(list(patterns(1,t))),len(list(patterns(2,t))),'ok')
        # original 9 by 9 JK polynomials in the quotient by f. No other ideal is used.
        idx={u:i for i,u in enumerate(v for v in exps(N,t,t//2) if not v[0])}
        Q=[]
        T=inputs(N,t-35)
        for i in range(0,len(T),75):
            Q.extend(wedge(N,v,True).get(full,zero) for v in T[i:i+75])
            A=coords(Q,idx)
            H=piv(A.transpose())
            Q=[Q[j] for j in H]
        verify(N,t,Q,F,idx)
        wedge.cache_clear()
    log('all marked inputs in the allowed nine-body subspaces over Q')
if __name__=='__main__':run()
