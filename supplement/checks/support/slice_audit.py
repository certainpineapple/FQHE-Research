"""Direct exterior-algebra checks from intact CF Slater rows.

Only the outside evaluation is before projection. The optional "inside" check
does apply the exact one-column electronic projection to the inside. These
finite tests do not assume that the outside projection is injective at the
small sizes below. Run: python -B slice_audit.py  [--inside]
Needs numpy and python-flint. No external data files or tables.
"""
from math import comb, factorial, prod
from itertools import combinations, permutations, product
from collections import defaultdict
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/'lib'))
import numpy as np
from flint import nmod_mat

if not __debug__:
    raise SystemExit('Run with assertions enabled.')
P=65521
rng=np.random.default_rng(20261227)
def fall(n,r):
    return prod(n-i for i in range(r))

def hole(m,l,s):
    # Full two-variable contraction by the invariant alternating tensor.
    if isinstance(s,tuple):
        # One fixed top-hole covector. Each (z,c) denotes c times evaluation at (1,z).
        assert l==2
        return [(-1)**r*sum(c*pow(z,i+2-r,P) for z,c in s)%P
                for r,i in product(range(3),range(m))]
    a=2-l
    row=[]
    for r,i in product(range(3),range(m)):
        val=0
        for b in range(a+1):
            # P: u^(m-1-i) v^i. Q: (-1)^r u^r v^(2-r).
            if i+2-r-a!=s:
                continue
            val+=((-1)**(b+r)*comb(a,b)*fall(m-1-i,a-b)*fall(i,b)
                  *fall(r,b)*fall(2-r,a-b))
        row.append(val%P)
    return row

def powers(x,m):
    out=np.ones((len(x),m),dtype=np.int64)
    for j in range(1,m):
        out[:,j]=out[:,j-1]*x%P
    return out

def exterior(m,k,holes):
    # With N-k exterior point evaluations and h missing orbitals, complementation
    # of the full determinant gives k rows spanning the common nullspace.
    j=3*m-len(holes)-k
    H=[hole(m,l,s) for l,s in holes]
    assert nmod_mat(H,P).rank()==len(holes)
    while True:
        y=rng.choice(np.arange(80,P,dtype=np.int64),size=j,replace=False)
        cols=rng.integers(0,P,size=(j,3),dtype=np.int64)
        A=(cols[:,:,None]*powers(y,m)[:,None,:]%P).reshape(j,3*m)
        U,n=nmod_mat(A.tolist()+H,P).nullspace()
        if n==k:
            B=np.array([[int(U[i,r]) for i in range(3*m)] for r in range(k)],
                       dtype=np.int64)
            assert not np.any(A@B.T%P) and not np.any(np.array(H)@B.T%P)
            return y,B.reshape(k,3,m)

def almost_rank(X):
    # Precision is exact: a nonzero minor modulo P is nonzero over Q.
    return nmod_mat(X.tolist(),P).rank()

def pre(m,k,holes,deficit=0):
    h=len(holes)
    j=3*m-h-k
    d=m+2*j
    dim=comb(3*d,k)
    expected=dim-deficit
    x=np.arange(d,dtype=np.int64)
    px=powers(x,m)
    count=dim+20
    table=np.empty((count,dim),dtype=np.int64)
    if k==2:
        u,v=np.triu_indices(3*d,1)
    for z in range(count):
        y,B=exterior(m,k,holes)
        cross=np.ones(d,dtype=np.int64)
        for e in y:
            cross=cross*(x-e)%P
        # Work AFTER factoring Delta_in^2 from the intact determinant.
        val=((B@px.T%P)*(cross*cross%P)%P).reshape(k,3*d)
        if k==1:
            table[z]=val[0]
        else:
            assert k==2
            table[z]=(val[0,u]*val[1,v]-val[0,v]*val[1,u])%P
    rank=almost_rank(table)
    print("before both projections",m,k,holes,"rank",rank,"ambient",dim,flush=True)
    assert rank==expected

def sign(p):
    return (-1)**sum(a>b for j,a in enumerate(p) for b in p[j+1:])

def squared_vandermonde(k):
    c=defaultdict(int)
    for p,q in product(permutations(range(k)),repeat=2):
        c[tuple(a+b for a,b in zip(p,q))]+=sign(p)*sign(q)
    return {a:v for a,v in c.items() if v}

def inside(m,holes,full=False,forbid_edge=False):
    # Still arbitrary on the outside. On the inside apply the projection to
    # all bidegree (F+2,2) columns and alternate the final Slater coefficients.
    k=3
    j=3*m-len(holes)-k
    F=7*m-2*len(holes)-5
    D=m+2*j
    terms=squared_vandermonde(k)
    weights=np.zeros((3,2*k-1,F+1),dtype=np.int64)
    shifts=np.zeros_like(weights)
    for r,e,t in product(range(3),range(2*k-1),range(F+1)):
        a=t+r-e
        if 0<=a<D:
            weights[r,e,t]=fall(t+r,r)*fall(F-t+2-r,2-r)
            shifts[r,e,t]=a
    t=np.array(list(combinations(range(F+1),k)),dtype=np.int64)
    count=len(t)+20
    rows=np.empty((count,len(t)),dtype=np.int64)
    for sample in range(count):
        y,B=exterior(m,k,holes)
        poly=np.array([1],dtype=np.int64)
        for v in y:
            poly=np.convolve(poly,np.array([v*v%P,-2*v,1]))%P
        V=np.array([[np.convolve(b,poly)%P for b in row] for row in B])
        S=np.zeros((k,2*k-1,F+1),dtype=np.int64)
        for r in range(3):
            S+=V[:,r,shifts[r]]*weights[r]
        S%=P
        a,b,c=(S[:,:,idx] for idx in t.T)
        out=np.zeros(len(t),dtype=np.int64)
        for (i,l,n),v in terms.items():
            x,y0,z=a[:,i],b[:,l],c[:,n]
            out+=v*(x[0]*(y0[1]*z[2]-y0[2]*z[1])+
                    x[1]*(y0[2]*z[0]-y0[0]*z[2])+
                    x[2]*(y0[0]*z[1]-y0[1]*z[0]))
        rows[sample]=out%P
    rank=almost_rank(rows)
    print("only inside projected",m,k,holes,"rank",rank,"ambient",len(t),
          "last-column-nonzero",bool(rows[:,-1].any()),flush=True)
    if full:
        assert rank==len(t)
    if forbid_edge:
        assert not rows[:,-1].any() and rank<len(t)

if __name__=='__main__':
    for l in range(3):
        pre(7,1,[(l,3+l)])
    pre(7,1,[(2,8)],deficit=1)
    pre(8,1,[(0,2),(1,4),(2,6)])
    pre(4,2,[(2,3)])
    pre(4,2,[(2,5)],deficit=3*(4+2*9)-1)
    pre(4,2,[(2,2),(2,3)])
    if '--inside' in sys.argv:
        inside(4,[(2,5)],forbid_edge=True)
        inside(4,[(2,3)],full=True)
    if '--rays' in sys.argv:
        rays=((2,3),(5,-7))
        pre(4,2,[(2,rays)],deficit=1)
        pre(4,2,[(2,rays+((7,11),))])
        inside(4,[(2,rays)],full=True)
        inside(4,[(2,1)])
    print("Direct low-particle slice checks passed.")

