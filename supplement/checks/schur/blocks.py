"""Canonical plane pair projectors in exact arithmetic. Python >=3.10 + python-flint.
The fixed CM occupation is zero; all orbital states are unnormalised.
No external Hamiltonian matrices are used.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'.deps'))
from flint import fmpq as Q, fmpq_mat as Mat
from itertools import combinations
from functools import cache
from math import comb, prod, factorial as fact
from collections import defaultdict
if not __debug__: raise RuntimeError("Run with assertions enabled.")


def orbitals(k,d):
    return tuple((r,l) for r in range(d+2*k+1) for l in range(3))


def degree(s):
    return sum(r-l for r,l in s)


def mass(s):
    return prod(fact(r)*fact(l) for r,l in s)


@cache
def basis(k,d):
    # Ascending guiding index, then cyclotron index.
    pool=orbitals(k,d)
    return tuple(s for s in combinations(pool,k) if degree(s)==d)


@cache
def orbital(o):
    r,l=o
    return [(r-j,l-j,(-1)**j*comb(l,j)*fact(r)//fact(r-j)) for j in range(min(r,l)+1)]


def jet(s):
    """Two physical orbitals, evaluated at z_1=t, z_2=t+u modulo u^2.
    The anti-holomorphic variables are independent. CM holomorphic exponent
    is fixed by the block and the three output labels.
    """
    w=defaultdict(int)
    for sign,p in [(1,s),(-1,s[::-1])]:
        for a,b,x in orbital(p[0]):
            for c,d,y in orbital(p[1]):
                w[b,d,0]+=sign*x*y
                w[b,d,1]+=sign*x*y*c
    return w


@cache
def pair(d):
    B=basis(2,d)
    n=len(B)
    J=[jet(s) for s in B]
    T=Mat([[j.get((b,c,r),0) for j in J] for b in range(3) for c in range(3) for r in range(2)])
    U,rk=T.rref()
    if not rk: return Mat(n,n)
    L=Mat([U.tolist()[i] for i in range(rk)])
    G=Mat(n,n)
    for i,s in enumerate(B): G[i,i]=mass(s)
    LG=L*G.inv()
    H=LG.transpose()*(LG*L.transpose()).inv()*L
    assert H*H==H and T*H==T and (G*H).transpose()==G*H
    return H


@cache
def pair_column(p):
    d=degree(p)
    B=basis(2,d)
    j=B.index(p)
    H=pair(d)
    return [(s,H[i,j]) for i,s in enumerate(B) if H[i,j]]


def act(s):
    out=defaultdict(Q)
    for i,j in combinations(range(len(s)),2):
        rest=tuple(u for l,u in enumerate(s) if l not in (i,j))
        for p,x in pair_column((s[i],s[j])):
            if set(p)&set(rest): continue
            sign=(-1)**(i+j-1+sum(a>b for a in p for b in rest))
            out[tuple(sorted(p+rest))]+=sign*x
    return out


def cm_basis(k,d):
    B=basis(k,d)
    T=basis(k,d-1)
    jmap={b:j for j,b in enumerate(B)}
    piv={}
    # A determinant at degree d-1 has a preimage candidate obtained by
    # raising the last guiding index. Its other derivatives strictly
    # increase max r with respect to that determinant.
    for t in T:
        r,l=t[-1]
        piv[t]=jmap[t[:-1]+((r+1,l),)]
    assert len(set(piv.values()))==len(T)
    pivots=set(piv.values())
    free=[i for i in range(len(B)) if i not in pivots]
    dep={t:[] for t in T}
    for i,s in enumerate(B):
        for j,(r,l) in enumerate(s):
            if not r or (r-1,l) in s: continue
            u=s[:j]+s[j+1:]
            v=(r-1,l)
            sign=(-1)**(j+sum(o<v for o in u))
            dep[tuple(sorted(u+(v,)))].append((i,r*sign))
    Y=[None]*len(B)
    for j,i in enumerate(free):
        Y[i]={j:Q(1)}
    for t in sorted(T,key=lambda t:t[-1][0]):
        idx=piv[t]
        col=defaultdict(Q)
        for i,z in dep[t]:
            if i==idx: diag=z
            else:
                assert Y[i] is not None
                for j,v in Y[i].items(): col[j]-=z*v
        Y[idx]={j:x/diag for j,x in col.items() if x}
    assert all(v is not None for v in Y)
    for t in T:
        err=defaultdict(Q)
        for i,z in dep[t]:
            for j,v in Y[i].items(): err[j]+=z*v
        assert not any(err.values())
    return B,free,Y


@cache
def relative_block(k,d):
    B,F,Y=cm_basis(k,d)
    n=len(F)
    M=Mat(n,n)
    lookup={s:i for i,s in enumerate(B)}
    # H is Hermitian for the diagonal Gram metric, so individual rows
    # follow from individual columns without building the full matrix.
    for b,s in enumerate(B):
        for i,u in Y[b].items():
            for j,v in Y[b].items(): M[i,j]+=mass(s)*u*v
    A=Mat(n,n)
    for i,b in enumerate(F):
        for p,x in act(B[b]).items():
            ratio=Q(mass(p),mass(B[b]))
            for j,v in Y[lookup[p]].items():
                A[i,j]+=ratio*x*v
    assert (M*A).transpose()==M*A
    ground=tuple((r,0) for r in range(k))
    a=F.index(lookup[ground]) if degree(ground)==d else None
    if a is not None:
        assert [i for i,col in enumerate(Y) if col.get(a)]==[F[a]]
        assert M[a,a]==mass(ground)
        assert all(i==a or not M[i,a] for i in range(n))
    return A,M,a


@cache
def green(k,t):
    H,M,a=relative_block(k,k*(k-1)//2)
    n=H.nrows()
    T=Mat(H.tolist())
    for i in range(n): T[i,i]+=t
    e=Mat(n,1)
    e[a,0]=1
    v=T.solve(e)
    assert T*v==e
    return v[a,0],(v.transpose()*M*v)[0,0]/M[a,a]


def fl(x):
    return int(x.p)/int(x.q)


def interval(x,n=15):
    h=10**n
    p=int(x.p)*h//int(x.q)
    return f'[{p}/{h},{p+1}/{h}]'


def run():
    print('pair d, dimension, projector rank')
    for d in range(-4,7):
        print(d,len(basis(2,d)),pair(d).rank(),flush=True)
    H,_,a=relative_block(2,1)
    w=H[a,a]
    assert H.rank()==1 and w==Q(8,87)
    print('pair probability',w)
    for k in (2,3,4):
        d=k*(k-1)//2
        A,M,t=relative_block(k,d)
        print('cluster N, all, CM=0, bare mean',k,len(basis(k,d)),A.nrows(),A[t,t],flush=True)
    f,f2=green(4,0)
    g,g2=green(4,1)
    ea=1/f
    eab=1/((1-w)*f+w*g)
    delta=eab-ea
    norms=[f2*ea**2,((1-w)*f2+w*g2)*eab**2]
    for name,x in [('f',f),('g',g),('e4',ea),('e4+2',eab),('delta',delta),
                   ('e4 / w',ea/w),('delta / w',delta/w),('RA^2',norms[0]),('RAB^2',norms[1])]:
        print(name,interval(x),flush=True)
    assert delta>0
    print('All metric and inverse identities proved over Q.')


if __name__=='__main__':
    run()
