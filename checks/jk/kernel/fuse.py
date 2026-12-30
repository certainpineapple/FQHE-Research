"""Confluent three-root restriction, exact ranks."""
from exact import *
@cache
def retained(T,b):
    # Expand the column left after a triple has been put at Y.
    if b==0:return {T:1}
    V={}
    for i,(h,t) in enumerate(T):
        for s in range(1,min(t,b)+1):
            for l in range(s,b+1):
                c=(-1)**s*comb(3,s)*comb(l-1,s-1)
                for B,v in retained(T[i+1:],b-l).items():
                    A=T[:i]+((h+l,t-s),)+B
                    if len(set(A))==len(A):inc(V,tuple(sorted(A)),c*v*sign(A))
    return V
def pmul(T,j):
    if j==0:return {T:len(T)}
    V={}
    for i,(h,t) in enumerate(T):
        U=T[:i]+((h+j,t),)+T[i+1:]
        if len(set(U))==len(U):inc(V,tuple(sorted(U)),sign(U))
    return V
@cache
def withG(T,d,m=3):
    # G(Y)^m/Y^(m*len(T))
    if not d:return {T:1}
    V={}
    if m:
        for j in range(min(len(T),d)+1):
            for U,c in emul(T,j).items():accum(V,(-1)**j*c,withG(U,d-j,m-1))
    return V
@cache
def block(L,n):
    def f(h,t,n):
        a=h+t
        return [(0,0,3),(0,3,3*a),(1,a,comb(a,2)+2*a*n)][t]
    def dt(n):
        A=[f(h,t,n) for h,t in L]
        return sum(sign(p)*prod(A[i][p[i]] for i in range(3)) for p in permutations(range(3)))
    return dt(n),dt(1)-dt(0)
def fused(T,b,shift=0):
    l=len(T)
    V={}
    for I in combinations(range(l),3):
        J=tuple(T[i] for i in I)
        loss=sum(h for h,t in J)+3*l-6-b
        if loss<0:continue
        c0,c1=block(tuple((h+shift,t) for h,t in J),l-3+3*shift)
        if not(c0 or (loss and c1)):continue
        A=tuple(T[i] for i in range(l) if i not in I)
        s=(-1)**(sum(I)+3)
        for d in range(loss+1):
            for B,x in retained(A,d).items():
                for j in range(loss-d+1):
                    if j and not c1:continue
                    for C,y in withG(B,loss-d-j).items():
                        if not j:inc(V,C,s*x*y*c0)
                        else:accum(V,s*x*y*c1,pmul(C,j))
    return V
def tripleop(k,e,b,shift=0):
    T=inputs(k,e)
    D=inputs(k-3,deg(k)+e-b-deg(k-3))
    idx={v:i for i,v in enumerate(D)}
    H=fmpz_mat(len(D),len(T))
    for j,C in enumerate(T):
        for v,c in fused(C,b,shift).items():H[idx[v],j]=c
    return H
def rows(k,e,j,b,q=1):
    t=deg(k)+e
    if b=='D':
        W=fp(k,e-1,j)
    else:
        if b>t-deg(k-q):return []
        W=fp(k-q,t-b-deg(k-q),j-(q==3))
    if not W:return []
    A=operator(k,e,b) if q==1 else tripleop(k,e,b)
    return (fmpz_mat(W)*A).tolist()
@cache
def fp(k,e,j):
    if e<0 or deg(k)+e<0:return []
    if j==0:return probes(k,e)
    if k==3:
        return [[block(T,0)[0] for T in inputs(3,e)]]
    t=deg(k)+e
    W=rows(k,e,j,'D')
    for q in ([3,1] if k>3*j else [3]):
        for b in range(t-max(0,deg(k-q)),(2*q*t+k-1)//k-1,-1):
            W+=rows(k,e,j,b,q)
    R=select_rows(W)
    if W and len(R)!=len(inputs(k,e)):
        assert fmpz_mat(W).rank()==len(R)
    print('fused',k,e,j,len(R),flush=True)
    kept.cache_clear()
    return R
if __name__=='__main__':
    for k,e in [(8,1),(9,1),(10,1),(11,2),(12,2),(13,2),(14,3)]:
        fp(k,e,2)
