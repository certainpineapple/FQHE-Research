"""Independent exact checks of (27), (43), (51) and (52).
No modular rank estimates. See the accompanying note for the all-size proof.
"""
from math import comb
from functools import cache
from sympy import SparseMatrix

def choose(n,i):
    return comb(n,i) if 0<=i<=n else 0

def bound(s,M,k):
    J=k+s-M-1
    w=2*s-M
    assert J>=0
    # A=1-x+x**2=(1-x)+x**2.
    r=0
    for i in range(min(J,w//2)+1):
        p=J-i-k-1
        j=w-2*i
        r+=choose(J,i)*(choose(p,j)*(-1)**j if p>=0 else comb(j-p-1,j))
    return r

def recurrence():
    count=0
    for s in range(31):
        for M in range(-1,2*s+2):
            for k in range(max(0,M+1-s),33):
                B=bound(s,M,k)
                if M>2*s:assert B==0
                elif M<=0:assert B==comb(s+k,s)
                elif k==0 or M==2*s:assert B==1
                elif M==1:assert B==comb(s+k-1,s-1)+comb(s+k-2,s-1)
                else:assert B==bound(s-1,M-2,k)+bound(s-2,M-3,k-1)
                count+=1
    print('recurrence and boundary identities',count,flush=True)

@cache
def parts(d,b,a):
    if d==0:return ((),)
    if a<=0:return ()
    return tuple((i,)+p for i in range(min(b,d),0,-1) for p in parts(d-i,i,a-1))

def add(A,B):
    for t,value in B.items():
        A[t]=A.get(t,0)+value
        if not A[t]:del A[t]

def mul(A,B):
    D={}
    for x,u in A.items():
        for y,v in B.items():
            w=tuple(sorted(x+y,reverse=True))
            D[w]=D.get(w,0)+u*v
    return {k:v for k,v in D.items() if v}

def rank(cols,rows):
    nonempty=[p for p in cols if p]
    mat=SparseMatrix(len(rows),len(nonempty),{(rows[t],j):u for j,p in enumerate(nonempty) for t,u in p.items()})
    return mat.to_DM().rank()

def check(a,b):
    n=a+b
    # Put C=1+2 sum g_i t^i and C^2=1+4 sum_{i<=b} y_i t^i.
    # The first s equations eliminate g_1,...,g_s by a triangular map.
    # The remaining ideal is (g_n,...,g_{2n-2}) in Q[y_1,...,y_b].
    @cache
    def g(i):
        A={(i,):1} if i<=b else {}
        for j in range(1,i):
            add(A,{t:-v for t,v in mul(g(j),g(i-j)).items()})
        return A
    @cache
    def product(p):
        if not p:return {():1}
        return mul(g(p[0]),product(p[1:]))
    dims=[]
    for h in range(min(a*(n-1),a*b+2)+1):
        rows={t:i for i,t in enumerate(parts(h,b,h))}
        rel=[mul(g(k),{m:1}) for k in range(n,min(2*n-2,h)+1) for m in parts(h-k,b,h-k)]
        image=[product(p) for p in parts(h,n-1,a)]
        d=rank(rel+image,rows)-rank(rel,rows)
        assert d==len(parts(h,b,a)),(a,b,h,d)
        dims.append(d)
    assert sum(dims)==comb(n,a)
    print('a,b',a,b,'degrees checked 0 through',len(dims)-1,'sum',sum(dims),flush=True)
    product.cache_clear()
    g.cache_clear()

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    recurrence()
    for n in range(2,10):
        for a in range(1,n):check(a,n-a)
