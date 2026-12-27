"""Exact 11-electron calculation for degrees 113,114,115."""
from collections import defaultdict
from itertools import permutations,combinations
from math import prod
import sympy as sp, json
import verify_all as va
from boundary import fall,sgn,contract
from cert15 import data
def mat(T,cols,n):
    return sp.Matrix([[z.get(t,0)for z in cols]for t in T])if T else sp.zeros(0,n)
def gamma(n,e,r):
    X=va.labels(n,e);Y=va.labels(n-3,e+r)
    C=[contract(b,r) for b in X]
    assert all(set(d)<=set(Y)for d in C)
    return mat(Y,C,len(X))
def raise_col(b,F):
    ans=defaultdict(int)
    n=len(b)
    for i,(d,r) in enumerate(b):
        for t,c in [(r,F-2*(n-1)+r-d),(r-1,r*(r-1-2*(n-1)))]:
            if not c:continue
            a=b[:i]+((d+1,t),)+b[i+1:]
            if len(set(a))==n:ans[tuple(sorted(a))]+=sgn(a)*c
    return dict(ans)
def raiser(n,e,F):
    X=va.labels(n,e);Y=va.labels(n,e+1)
    C=[raise_col(b,F)for b in X]
    assert all(set(d)<=set(Y) for d in C)
    return mat(Y,C,len(X))
def cut(b,powers):
    ans=defaultdict(int)
    m=len(b)-len(powers)
    for i in permutations(range(len(b)),len(powers)):
        s=tuple(r for r in range(len(b))if r not in i)
        v=tuple(b[k] for k in s)
        if sum(d for d,r in v)!=sum(d for d,r in va.labels(m,0)[0]):continue
        lead=0
        for a in permutations(range(len(i))):
            for c in permutations(range(len(i))):
                x=[2*m+u+v1 for u,v1 in zip(a,c)]
                if tuple(z+b[t][0]for z,t in zip(x,i))!=powers:continue
                lead+=sgn(a)*sgn(c)*prod(fall(z,b[t][1])for z,t in zip(x,i))
        if lead:ans[v]+=sgn(s+i)*lead
    return dict(ans)
def run(e):
    n=11
    X=va.labels(n,e)
    A=gamma(n,e,0)
    B=raiser(8,e-1,14)*gamma(n,e,-1) if e else sp.zeros(*A.shape)
    H=sp.eye(len(X))
    if e==2:
        T=[gamma(n,e,-2)]
        for powers in [(24,),(21,23)]:
            C=[cut(b,powers)for b in X]
            T.append(mat(va.labels(n-len(powers),0),C,len(X)))
        H=sp.Matrix.hstack(*sp.Matrix.vstack(*T).nullspace())
    dd=json.loads((va.home/'local'/f'disk_8_{54+e}.json').read_text('utf8'))
    data(8,54+e)
    assert [tuple(map(tuple,b)) for b in dd['operator_lists']]==va.labels(8,e)
    D=sp.Matrix(dd['right_kernel_as_rows'])
    if D.rows:
        V=sp.Matrix.vstack(*(y.T for y in D.nullspace()))
        A=V*A;B=V*B
    A=A*H;B=B*H
    piv=list(A.T.rref()[1])
    print('t',113+e,'dim',H.shape,A.shape,len(piv),'rows',piv,flush=True)
    assert len(piv)==A.cols
    z=sp.Symbol('z')
    q=-(A[piv,:].inv()*B[piv,:])
    pol=sp.Poly(q.charpoly(z).as_expr(),z)
    print('det',sp.factor(pol.as_expr()),'roots',pol.ground_roots(),flush=True)
    assert not [r for r in pol.ground_roots()if r.is_integer and r>=1]
if __name__=='__main__':
    for e in range(3):run(e)
