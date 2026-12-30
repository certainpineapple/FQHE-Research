"""Linear dependence certificates from residues. Integers prior to reductions."""
from jets import *
@cache
def emul(T,j):
    V={}
    for I in combinations(range(len(T)),j):
        S=tuple((h+(i in I),t) for i,(h,t) in enumerate(T))
        if len(set(S))==len(T):inc(V,tuple(sorted(S)),sign(S))
    return V
def accum(V,c,D):
    for t,w in D.items():inc(V,t,c*w)
@cache
def hmul(T,j):
    if not j:return {T:1}
    V={}
    for a in range(1,min(len(T),j)+1):
        for U,c in emul(T,a).items():accum(V,c*(-1)**(a-1),hmul(U,j-a))
    return V
def relations(k,e,r=3):
    t0=sum(x for x,y in shifts(k,r))+e
    T=inputs(k,e,r)
    # Use tr(z^m col)
    for m in range(t0-sum(x for x,y in shifts(k+1,r))+1):
        for B in formcols(k+1,t0-m,r):
            V={}
            for i,(h,t) in enumerate(B):
                T1=B[:i]+B[i+1:]
                for j in range(min(k,h+m)+1):
                    c=(-1)**(i+j)*comb(k-j,t+1)
                    if c:
                        for U,x in emul(T1,j).items():accum(V,c*x,hmul(U,h+m-j))
            yield [V.get(u,0)%P for u in T]
def relbasis(k,e,r=3):
    R={}
    for v in relations(k,e,r):update(R,v)
    return R
def upper(k,e):
    return len(inputs(k,e))-len(relbasis(k,e))
if __name__=='__main__':
    for k in range(4,16):
        print(k,[upper(k,e) for e in range(5)],flush=True)
