"""Exact homogeneous lifting of the initial generators in centered Fitting coordinates."""
from pair_all_linear import *
from math import lcm
def normalize(f):
    return f//f.content() if f else f
def mulmon(n,h):
    return ring(n).from_dict({h:1})
@cache
def column(k,j,b):
    # divide (z^j)*(f^(b)/b! -z^(3-b) * ... f'''/6) by f'''/6
    # all entries rescaled by a common constant for this column
    X=vars0(k)
    U=[(-1)**i*comb(k-i,3)*X[i] if i!=1 else X[i]*0 for i in range(k-3,-1,-1)]
    v=[pcoeff(k,b,i)*X[i] if i!=1 else 0*X[i] for i in range(k-b,-1,-1)]
    a=[0*X[0]]*j+v
    while len(a)>=len(U):
        z=a.pop()
        if not z:continue
        a=[p*comb(k,3) for p in a]
        for h in range(len(U)-1):a[h-len(U)+1]-=z*U[h]
    g=gcd(*(int(t.content()) for t in a))
    return [t//g for t in a]
@lru_cache(maxsize=1300)
def minors(k,C):
    if not C:return {0:vars0(k)[0]}
    V=minors(k,C[:-1]);B={}
    for i,p in enumerate(column(k,*C[-1])):
        if not p:continue
        for m,f in V.items():
            if m>>i&1:continue
            g=f*p
            if (m>>i).bit_count()%2:g=-g
            u=m|1<<i
            if u in B:B[u].iadd(g)
            else:B[u]=g
    return B
@cache
def det(k,C):return normalize(minors(k,C).get((1<<(k-3))-1,vars0(k)[0]*0))
def gb0(k,D):
    G={};Y=defaultdict(list)
    A=set()
    for t,(L,T,H) in D.items():
        A.update(T)
        F=[det(k,C) for C in T]
        J=fmpz_mat([[f[a] for a in L] for f in F])
        X,d=J.inv().numer_denom()
        for i,a in enumerate(L):
            g=ring(k).constant(0)
            for j,f in enumerate(F):
                if X[i,j]:g.iadd(f*X[i,j])
            g=normalize(g)
            nz=[m for m in g.monoms() if sum(m)<=k-3]
            assert min(nz)==a and all(sum(v)==k-3 for v in nz)
            G[a]=(g,t)
    for C in gen(k):
        if C not in A:Y[w(k,C)].append(C)
    return G,Y
def shadows(k,G,t):
    V={}
    for m,(g,d) in G.items():
        if d>t:continue
        for h in exps(k,t-d,None):
            a=tuple(x+y for x,y in zip(m,h))
            if a not in V:V[a]=g*mulmon(k,h)
    return V
def reduceQ(k,t,G,target):
    F=[f for f in target if f]
    V=shadows(k,G,t)
    count=0
    for a in sorted(V,key=lambda m:(sum(m),m)):
        g=V[a];p=g[a]
        for i,f in enumerate(F):
            x=f[a]
            if not x:continue
            c=gcd(int(p),int(x))
            f=f*(p//c)-g*(x//c)
            if count%10==9:f=normalize(f)
            F[i]=f
        count+=1
    return V,[f for f in F if f]
def check(k):
    D=matrix0(k,gen(k))
    G,Y=gb0(k,D)
    log('generated',k,len(G),sum(map(len,Y.values())),max(len(g) for g,d in G.values()),max(len(str(abs(g[u]))) for u,(g,d) in G.items()))
    for t,T in sorted(Y.items()):
        asrc=[det(k,C) for C in T]
        V,F=reduceQ(k,t,G,asrc)
        log('Q',k,t,len(T),len(V),len(F))
        if F:print('error',k,t,min(F[0].monoms(),key=lambda m:(sum(m),m)));raise ValueError
    minors.cache_clear();det.cache_clear()
    return G
if __name__=='__main__':
    assert __debug__
    for k in range(5,10):check(k)
