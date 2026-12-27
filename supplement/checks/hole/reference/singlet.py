from boundary import *
def nxt(k):
    m=occupied(k)
    return tuple(tuple(sorted(m[:i]+m[i+1:]+((k//3-1,r),)))for i in range(k-3,k) for r in range(3))
@lru_cache(None)
def evaluate(seq,x):
    return three(seq,x)
@lru_cache(None)
def con(seq,ds):
    if not ds:return {seq:1}
    return collapse(con(seq,ds[:-1]),ds[-1])
def val(seq,ds,z):
    return sum(a*evaluate(b,z)for b,a in con(seq,tuple(sorted(ds))).items())
def run():
    z=sp.symbols('x y z')
    h=sp.Symbol('h')
    def K(p):return sum(x*x*sp.diff(p,x) for x in z)
    for k in [12]:
        C=sp.Matrix([[contract(a,0).get(b,0)for a in nxt(k)]for b in nxt(k-3)])
        print(k,C.det())
        assert C.det()!=0
        assert contract(occupied(k),0)=={occupied(k-3):132}
    def d(c):
        out=0
        for i,(a,r) in enumerate(c):
            u=c[:i]+((a-1,r),)+c[i+1:]
            if a+r and len(set(u))==len(u):
                assert tuple(sorted(u))==occupied(len(c))
                out+=sgn(u)*(a+r)
        return out
    for k in [9,12]:
        n=(k-3)//3
        B=nxt(k)
        def c(a,b,r=0):
            return sp.Matrix([[val(s,(a,b,r)[:n],z) for s in B]])
        A=sp.Matrix([[d(s)for s in B]]).col_join(c(0,0))
        print(k,A.rank(),flush=True)
        for t in range(5):
            for b in range(t//2+1):
                a=t-b
                Y=c(a,b).applyfunc(K)-(a+1)*c(a+1,b)-(b+1)*c(a,b+1)
                if k==12:Y-= (h-2)*c(a,b,1)
                pp=[sp.Poly(w,z)for w in Y]
                for j in range(t+2):
                    for l in range(t+2-j):
                        row=sp.Matrix([[q.coeff_monomial((j,l,t+1-j-l))for q in pp]])
                        if not row.is_zero_matrix:A=A.col_join(row)
            print('t',t,A.shape,flush=True)
            ids=A.T.subs(h,41).rref()[1]
            if len(ids)==9:
                T=A[list(ids),:]
                f=sp.factor(T.det(method='domain-ge'))
                print(ids,f)
                if k==9:
                    assert f!=0
                    break
                q=sp.Poly(f,h)
                if all(not (r.is_Integer and r>=3) for r in q.ground_roots()):break
        else:
            raise AssertionError('No valid minor')
if __name__=='__main__':run()

