"""Recompute the two and three level single-hole Ward vectors and cap matrices.
Run python -B compare.py. Python 3.10+, SymPy. All arithmetic is exact.
"""
from itertools import combinations,product
from collections import defaultdict
from functools import cache
from math import prod
from sympy import Matrix, symbols, zeros, Rational, expand, binomial, factor
p=symbols('p')

def sign(v):
    return (-1)**sum(x>y for i,x in enumerate(v)for y in v[i+1:])

def clean(z):
    return {x:expand(y) for x,y in z.items() if expand(y)!=0}

def rep(v):
    return '/'.join(''.join(str(a) for j,a in v if j==l) for l in range(-1,max(j for j,a in v)+1))

def basis(q,e,target=False):
    rows=[(j,a)for j in range(-1,q-1+e)for a in range(1,q+1)]
    k={2:4,3:8}[q]-target
    m=sum(j for j,_ in rows[:k])
    return [v for v in combinations(rows,k) if sum(j for j,_ in v)==m+e]

def X(q):
    (v,)=[v for v in basis(q,0) if all(a>j for j,a in v)]
    return v

def ward(q):
    v=X(q)
    R=defaultdict(int)
    B=defaultdict(int)
    for indices,Z,c in [([(i,) for i,(j,a) in enumerate(v) if j>=0 and a==j+1],R,1),
                        (combinations(range(len(v)),2),B,p)]:
        for I in indices:
            w=tuple((j+(2//len(I) if i in I else 0),a) for i,(j,a) in enumerate(v))
            if len(set(w))==len(v):
                Z[tuple(sorted(w))]+=c*sign(w)
    print('q',q,'X',rep(v))
    for t,z in [('single row',R),('pair',B)]:
        print(t,{rep(x):y for x,y in clean(z).items()})
    return {a:R[a]+B[a] for a in set(R)|set(B) if R[a]+B[a]!=0 and any(r<=j for j,r in a)}

@cache
def shift(v,u):
    if u<0 or not v and u:return {}
    if not u:return {v:1}
    out=defaultdict(int)
    (j,r),*tail=v
    for b in range(u+1):
        z=(j+b,r)
        for rem,c in shift(tuple(tail),u-b).items():
            if z in rem:continue
            S=(z,)+rem
            out[tuple(sorted(S))]+=sign(S)*(-1)**b*prod(p-l for l in range(b))*Rational(1,prod(range(1,b+1)))*c
    return clean(out)

def contract(q,s,v):
    D=defaultdict(int)
    for i,(j,a) in enumerate(v):
        if j<s:continue
        w=(-1)**i*prod(Rational(s-i,a-i) for i in range(1,q+1) if a!=i)
        if not w:continue
        for y,c in shift(v[:i]+v[i+1:],j-s).items():D[y]+=w*c
    return clean(D)

def cap(q,e,V):
    cols=basis(q,e)
    ok=[i for i,v in enumerate(cols) if all(a>j for j,a in v)]
    M=zeros(0,len(cols))
    for s in range(1,e+q-1):
        rows=basis(q,e+q-2-s,True)
        sub=[contract(q,s,v) for v in cols]
        assert all(set(x)<=set(rows) for x in sub)
        M=M.col_join(Matrix([[x.get(u,0) for x in sub] for u in rows]))
    assert M[:,ok].is_zero_matrix
    if e==2:
        assert set(V)<=set(cols) and not any(cols[i] in V for i in ok)
        v=Matrix([V.get(c,0) for c in cols])
        assert (M*v).applyfunc(expand).is_zero_matrix
        if q==3:
            old={'123/123/3//2':-1,'123/123//23':2,'123/13/23/2':2,
            '123/23/12/3':2,'123/23/13/2':-2,'123/23/23/1':1,'23/123/123':2}
            assert {rep(x):expand(y+p*0).subs(p,2) for x,y in V.items()}==old
            print('all 7 entries coincide with Eq. (25) at p=2')
    A=M.subs(p,2)
    J=A.rref()[1]
    I=A[:,J].T.rref()[1]
    det=factor(M.extract(I,J).det(method='domain-ge'))
    print('e',e,'shape',M.shape,'p=2 rank',len(J),'null',M.cols-len(J),'CF',len(ok),'maximal minor in p',det)
    assert M.cols-len(J)==len(ok)+(e==2)

if __name__=='__main__':
    for q in (2,3):
        V=ward(q)
        for e in range(3): cap(q,e,V)

