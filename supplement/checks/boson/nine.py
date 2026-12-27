"""Integer witness for the obstruction to a universal nine-body B model.
Only the Python standard library is required.  Run with assertions enabled.
No rank over a finite field, numerical tolerance or evaluation point is used.
"""
from collections import Counter
from functools import cache
from math import factorial, prod, comb
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run Python without -O.")

@cache
def parts(n,t,F=12):
    """Weakly increasing tuples ordered lexicographically from the last slot."""
    if n==0:
        return ((),) if t==0 else ()
    if t<0 or t>n*F:
        return ()
    return tuple(p+(a,) for a in range((t+n-1)//n,min(t,F)+1)
                 for p in parts(n-1,t-a,a))

def mult(p):
    return prod(factorial(v) for v in Counter(p).values())

def det(A):
    """Fraction-free Bareiss elimination."""
    A=[row[:] for row in A]
    n=len(A)
    assert all(len(row)==n for row in A)
    s=d=1
    for i in range(n-1):
        if A[i][i]==0:
            k=next((j for j in range(i+1,n) if A[j][i]),None)
            if k is None:
                return 0
            A[i],A[k]=A[k],A[i]
            s=-s
        x=A[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                u=x*A[j][k]-A[j][i]*A[i][k]
                assert u%d==0
                A[j][k]=u//d
        d=x
    return s*A[-1][-1]

def check_state(raw):
    P=parts(12,72)
    assert len(raw)==len(P)==61108
    assert all(type(x) is int for x in raw)
    f=dict(zip(P,raw))
    assert f[(0,0,0,2,4,5,7,8,10,12,12,12)]==18
    # Coefficients of the total derivative in ordered monomials.
    assert len(parts(12,71))==60981
    for q in parts(12,71):
        v=0
        for i,a in enumerate(q):
            if a<12:
                p=tuple(sorted(q[:i]+(a+1,)+q[i+1:]))
                v+=(a+1)*f[p]
        assert v==0
    for q in P:
        assert f[q]==f[tuple(12-a for a in reversed(q))]
    # f(0,0,0, 1,1,1, -1,-1,-1, y,y,y), coefficient of y^36.
    v=0
    for b in range(37):
        for p in parts(3,36-b):
            for q in parts(3,b):
                mu=(0,0,0)+tuple(sorted(p+q))+(12,12,12)
                v+=(-1)**b*(6//mult(p))*(6//mult(q))*f[mu]
    assert v==0
    print('state',len(P),'nonzero',sum(bool(x) for x in raw),
          'derivative checks',len(parts(12,71)),'four triples',v,flush=True)
    return f

def key(p):
    # One base-16 digit per exponent. Occupations do not exceed nine.
    return sum(1<<(4*x) for x in p)

def determinant(seq,idx):
    """det(w_i(b) X_{b+d_i}), 0 <= b <= 8. Coefficients before mult."""
    assert len(seq)==9 and sum(d for d,r in seq)==18
    assert len(set(map(tuple,seq)))==9
    terms=[]
    for d,r in seq:
        assert type(d) is int and type(r) is int
        assert -2<=d<=6 and max(-d,d-4,0)<=r<=2
        row=[]
        for b in range(9):
            w=comb(b if d<=4 else 8-b,r)
            if w:
                x=b+d
                assert 0<=x<=12
                row.append((1<<b,1<<(4*x),w))
        terms.append(row)
    out={}
    def walk(i,mask,h,c):
        if i==9:
            j=idx[h]
            out[j]=out.get(j,0)+c
            return
        for bit,d,w in terms[i]:
            if mask&bit:
                # Count smaller, as yet unused b's, hence inversions.
                z=-c if (mask&(bit-1)).bit_count()%2 else c
                walk(i+1,mask^bit,h+d,z*w)
    walk(0,511,0,1)
    return [(i,x) for i,x in out.items() if x]

def move(t,a):
    """Action on divided coefficients f_mu/mult(mu), a = -1 or 1."""
    P=parts(9,t)
    Q=parts(9,t+a)
    dest={p:i for i,p in enumerate(Q)}
    M=[[] for q in Q]
    for i,p in enumerate(P):
        for x,m in Counter(p).items():
            y=x+a
            if 0<=y<=12:
                q=list(p)
                q.remove(x)
                q=tuple(sorted(q+[y]))
                M[dest[q]].append((i,m*(x if a<0 else 12-x)))
    return M

def act(M,v):
    return [sum(w*v[i] for i,w in line) for line in M]

def check_expansions(data,f):
    P=parts(9,54)
    Q=parts(3,18)
    R=data['rows']
    W=data['W']
    X=data['expressions']
    n=len(P)
    assert (n,len(Q),len(R),len(X),len(W))==(8150,25,195,25,25)
    assert all(type(v) is int for row in W for v in row)
    assert det(W)!=0
    for z in X:
        assert len(z['a'])==len(R) and all(type(x) is int for x in z['a'])
        assert type(z['d']) is int and z['d']!=0
        assert type(z['j']) is int and 0<=z['j']<=19
    idx={key(p):i for i,p in enumerate(P)}
    assert len(idx)==n
    sums=[[0]*n for _ in X]
    for l,seq in enumerate(R):
        line=determinant(seq,idx)
        for v,z in zip(sums,X):
            a=z['a'][l]
            if a:
                for i,x in line:
                    v[i]+=a*x
        if (l+1)%50==0 or l+1==len(R):
            print('determinants',l+1,flush=True)
    down=move(54,-1)
    up=move(53,1)
    T=[[f[tuple(sorted(p+q))] for q in Q] for p in P]
    mults=[mult(p) for p in P]
    for i,(v,w,z) in enumerate(zip(sums,W,X,strict=True)):
        j=z['j']
        for h in range(20):
            if h!=j:
                r=h*(h+1)
                b=act(up,act(down,v))
                v=[x-r*y for x,y in zip(b,v)]
        for p in range(n):
            assert mults[p]*v[p]==z['d']*sum(a*b for a,b in zip(w,T[p])),(i,p)
        print('column',i+1,'j',j,'checked',n,flush=True)
    print('integer identities',n*len(Q),flush=True)

def main():
    data=json.loads(Path(__file__).with_name('nine_data.json').read_text(encoding='utf8'))
    f=check_state(data['f'])
    check_expansions(data,f)
    print('All nine-body witness identities passed.')

if __name__=='__main__':
    main()
