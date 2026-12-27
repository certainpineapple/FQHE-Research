"""Exact projective interpolation tests for the bosonic 3/4 parent.

Every source, derivative, candidate kernel and ambient dimension is computed
over Q by integer linear algebra. Only lower bounds on ranks of explicit
rational evaluation equations use the prime P defined below. Cases use
(k,j,d,alpha,gamma,wx,wy); d is the rational degree of T_{k,j}.
"""
from itertools import combinations
from math import prod, factorial, comb
from jets import (labels, size, s, image, deriv, cut, block, jet, stack,
                  sign, index, matrix, unit, Z, basis)
from math import isqrt
from flint import nmod_mat as Mod

P = 65521
assert all(P%i for i in range(2,isqrt(P)+1))

def columns(A,sel):
    return matrix([[v[i] for i in sel] for v in A.tolist()],len(sel))

def quotient(R,L):
    """Integer representatives for an independent basis of R(ker L)."""
    if not L.nrows():return columns(unit(R.ncols()),[next(i for i,v in enumerate(row) if v) for row in R.tolist()])
    B=basis(L)
    assert stack(R,B).rank()==R.nrows()
    Q,n=B.nullspace()
    C=columns(Q,range(n))
    assert (L*C).is_zero()
    t=basis(R*C)
    sel = [next(i for i,w in enumerate(row) if w) for row in t.tolist()]
    C = columns(C,sel)
    assert (R*C).rank()==R.nrows()-B.nrows()
    return C

def raising(l,e,F):
    """The action of sum(z_i^2*d/dz_i-F*z_i) in right-ordered labels."""
    rows=[[0]*size(l,e) for _ in labels(l,e+1)]
    dest=index(l,e+1)
    for i,seq in enumerate(labels(l,e)):
        for j,(d,r) in enumerate(seq):
            for a,h in ((r,d-r+l-1-F),(r-1,r*(r+1+F))):
                u=d+1,a
                if h and u not in seq:
                    new=seq[:j]+(u,)+seq[j+1:]
                    rows[dest[tuple(sorted(new))]][i]+=h*sign(new)
    return matrix(rows,size(l,e))

def source(k,j,d,ax,ay,m,q=1,gate=True):
    """Possible coefficient of x^m (q=1) or y^m (q=3) in E_j f."""
    l=k+3*j;N=l-q;n=k-(q==1);u=j-(q==3)
    assert m>=0
    t=s(l)+d-s(k);v=t-m-s(N)
    A=ax+4*j;B=ay+4*(l-3)
    assert q in (1,3) and v>=0 and n>=1
    g=k if q==1 else j
    cap=A if q==1 else B
    R=image(n,u,v)
    rows=[image(n-3,u+1,v)] if gate and n>=3 else []
    w=cap-m+1
    assert w>=1
    D=None
    for c in range(min(w,v)+1):
        if c:D=deriv(N,v) if c==1 else deriv(N,v-c+1)*D
        if c==w:
            rows.append(image(n,u,v-c)*D)
            continue
        # A cap after removal of one coordinate costs the order of the
        # pair factor minus the deficit from its highest individual power.
        a1=A-max(0,(2 if q==3 else 0)-(w-1-c))
        b1=B-max(0,(12 if q==3 else 2)-(w-1-c))
        for t1,limit in [(1,a1),(3,b1)]:
            if t1==3 and not u:continue
            for b in range(s(N)+v-c-limit-s(N-t1)):
                H=block(n,u,v-c,t1,b)
                rows.append(H*D if c else H)
    # Equality after exchanging two variables of the same type.
    z=s(N)+v-m-s(N-q) if g>1 else 0
    for a in range(1,z+1):
        if a<=v:
            E=deriv(N,v) if a==1 else deriv(N,v-a+1)*E
        if not a%2:continue
        b=z-a
        K=prod(range(m+1,m+a+1))*cut(N,v,q,b)
        if v>=a:K=K+cut(N,v-a,q,b)*E
        rows.append(image(n-(q==1),u-(q==3),b)*K)
    C=quotient(R,stack(*rows) if rows else Z(0,R.ncols()))
    return v,C

def choose(n,k):
    return comb(n,k) if n>=0 else (-1)**k*comb(-n+k-1,k)

def series(linear,order):
    """Coefficients of the product of (1+x*t)^n."""
    a=[1]+[0]*order
    for x,n in linear:
        b=[choose(n,i)*pow(x,i,P)%P for i in range(order+1)]
        a=[sum(a[t-i]*b[i] for i in range(t+1))%P for t in range(order+1)]
    return a

class Evaluate:
    """All signed determinant coefficients on the specified labels.

    The omitted constant is 12^j * (-1)^(k*j) / 2^(k-1). It is put back
    in Residues.values, so x and y blocks have consistent normalization.
    """
    def __init__(self,k,j,seqs):
        self.k=k;self.j=j;self.l=l=k+3*j
        self.rows=sorted(set(u for S in seqs for u in S))
        code={u:i for i,u in enumerate(self.rows)}
        self.ids=ids=[tuple(code[u] for u in S) for S in seqs]
        self.pivot=piv=ids[0]
        self.other=other=[r for r in range(len(self.rows)) if r not in piv]
        dic={v:i for i,v in enumerate(other)}
        self.parts=[]
        for S in ids:
            out=[i for i,u in enumerate(piv) if u not in S]
            new=[u for u in S if u not in piv]
            T=list(piv)
            for i,r in zip(out,new):T[i]=r
            self.parts.append((out,[dic[u] for u in new],sign(T)))
    def left(self,x,Y):
        # B(d,r) applied to z^p H(z) at x with H=prod(z-y)^3.
        z=prod(pow(x-y,3,P) for y in Y)%P
        w=[pow(x-y,-1,P) for y in Y]
        ez=3*sum(w)%P
        h0,h1,h2=z,z*ez%P,z*(ez*ez-3*sum(t*t for t in w))%P
        h2x,h1x=h2*x*x%P,h1*x%P
        return [tuple((h0, h1x+a*h0, h2x+2*a*h1x+a*(a-1)*h0)[r]
                    *pow(x,a-r,P)%P for a in range(d+r,d+r+self.k))
                for d,r in self.rows]
    def right(self,Y):
        return [tuple(0 if d+i<0 else jet((d,r))[i]*pow(y,d+i,P)%P
                      for y in Y for i in range(3)) for d,r in self.rows]
    def minor(self,M,fast):
        if not fast:
            return [int(Mod([M[i] for i in S],P).det()) for S in self.ids]
        B=Mod([M[i] for i in self.pivot],P)
        base=int(B.det())
        if not base:
            if Mod(M,P).rank()<self.l:
                return [0]*len(self.ids)
            return self.minor(M,False)
        if not self.other:return [base]
        D=(Mod([M[i] for i in self.other],P)*B.inv()).tolist()
        D=[[int(z) for z in v] for v in D]
        ans=[]
        for out,enter,sg in self.parts:
            n=len(out)
            if n==0:q=1
            elif n==1:q=D[enter[0]][out[0]]
            elif n==2:
                i,j=out;a,b=enter
                q=D[a][i]*D[b][j]-D[a][j]*D[b][i]
            else:q=int(Mod([[D[u][v] for v in out] for u in enter],P).det())
            ans.append(base*sg*q%P)
        return ans
    def __call__(self,X,Y,fast=True):
        # Repeated signs select precisely the multilinear coefficient.
        assert len(X)==self.k and len(Y)==self.j and all(X)
        L=[self.left(x,Y) for x in X]
        right=self.right(Y)
        M=[tuple(sum(v)%P for v in zip(*u)) for u in zip(*L)]
        a=[0]*len(self.ids)
        for i in range(2**(self.k-1)):
            if i:
                g=i^(i>>1)
                pos=(i&(-i)).bit_length()-1
                h=-2 if (g>>pos)&1 else 2
                M=[tuple((a+h*b)%P for a,b in zip(A,B)) for A,B in zip(M,L[pos])]
            vals=self.minor([X+Y for X,Y in zip(M,right)],fast)
            a=[s+t for s,t in zip(a,vals)] if not i%2 else [s-t for s,t in zip(a,vals)]
        scalar=prod(pow(y-x,9,P) for x,y in combinations(Y,2))
        return [v*scalar%P for v in a]

class Residues:
    """One type of nodes in the Hermite residue equations."""
    def __init__(self,k,j,d,ax,ay,m,v,C,q,wx,wy):
        self.q=q
        self.k=k;self.j=j;self.m=m;self.dim=C.ncols()
        N=k+3*j-q
        self.A=A=ax+4*j;self.B=B=ay+4*(k+3*j-3)
        self.w=w=(A if q==1 else B)-m+1
        self.slack=slack=k*ax+j*ay-2*d
        self.cnt=k*wx+j*wy-slack-1
        self.wx,self.wy=wx,wy
        assert self.cnt>=0 and slack>=0
        mats={}
        for a in range(w):
            if a>v:break
            if a:C=deriv(N,v-a+1)*C
            U=C
            for b in range(a+1):
                if b:U=raising(N,v-a+b-1,A)*U
                den=prod(range(m+1,m+a+1))*factorial(b)
                for seq,row in zip(labels(N,v-a+b),U.tolist(),strict=True):
                    if not any(row):continue
                    z=mats.setdefault(seq,[0]*(w*self.dim))
                    for i,c in enumerate(row):
                        z[(a-b)*self.dim+i]+=int(c)*pow(den,-1,P)
        self.data=Mod([[a%P for a in row] for row in mats.values()],P)
        self.eval=Evaluate(k-(q==1),j-(q==3),list(mats))
    def values(self,X,Y,fast=True,lead=False):
        assert len(set(X+Y))==len(X)+len(Y)
        k,j,A,B,w,c=self.k,self.j,self.A,self.B,self.w,self.dim
        F=[[0]*c for _ in range(self.cnt+int(lead))]
        wx,wy=self.wx,self.wy
        for x in (X if self.q==1 else Y):
            U=[v-x for v in X if v!=x];V=[v-x for v in Y if v!=x]
            L=prod(pow(u,A-wx,P) for u in U)*prod(pow(v,B-wy,P) for v in V)%P
            Xp=[pow(u,-1,P) for u in U];Yp=[pow(v,-1,P) for v in V]
            data=self.eval(Xp,Yp,fast)
            vals=[int(a) for a in Mod([data],P)*self.data]
            poly=series([(-v,-wx) for v in Xp]+[(-v,B-3*A-wy) for v in Yp],w-1)
            for h in range(len(F)):
                for r,a in enumerate(poly):
                    for i in range(c):
                        F[h][i]+=L*a*vals[c*r+i]
                poly=[(x*poly[i]+(poly[i-1] if i else 0))%P for i in range(w)]
        n=k-int(self.q==1);z=j-int(self.q==3)
        scalar=(-1)**(n*z)*pow(12,z,P)*pow(2,1-n,P)%P
        return [[u*scalar%P for u in R] for R in F]


def points(k,j,i):
    z=13127*(i+1)+79
    a=[]
    while len(a)<k+j:
        z=(z*16807)%2147483647
        if z%P not in a:a.append(z%P)
    return a[:k],a[k:]

def dim(k,j,e,gate=True):
    if e<0:return 0
    return image(k,j,e).nrows()-(image(k-3,j+1,e).nrows() if gate and k>=3 else 0)

def realspace(k,j,d,ax,ay,gate=True):
    l=k+3*j;t=s(l)+d-s(k);e=d-s(k)
    A=ax+4*j;B=ay+4*(l-3)
    R=image(k,j,e)
    rows=[image(k-3,j+1,e)] if gate and k>=3 else []
    rows.extend(block(k,j,e,1,b) for b in range(t-A-s(l-1)))
    if j:rows.extend(block(k,j,e,3,b) for b in range(t-B-s(l-3)))
    if e:rows.append(image(k,j,e-1)*deriv(l,e))
    return quotient(R,stack(*rows) if rows else Z(0,R.ncols()))

def out(*a):print(*a,flush=True)

def certify(case,expected=None,maxiter=100,check=True,gate=True):
    """Stop at the proved dimension, never at an apparently stable rank."""
    k,j,d,ax,ay,wx,wy=case
    l=k+3*j
    e=d-s(k)
    if expected is None:expected=dim(k,j,e,gate)-dim(k,j,e-1,gate)
    if check and expected:
        T=realspace(k,j,d,ax,ay,gate)
        assert T.ncols()==expected
    A=ax+4*j;B=ay+4*(l-3)
    R=[];M=[];Z0=[]
    dim_x=dim_y=0
    assert k*ax+j*ay-2*d>=0
    for q,w,cap in [(1,wx,A),(3,wy,B)]:
        if not w:continue
        m=cap-w+1
        v,C=source(k,j,d,ax,ay,m,q,gate)
        if q==1:dim_x=C.ncols()
        else:dim_y=C.ncols()
        if C.ncols():
            R.append(Residues(k,j,d,ax,ay,m,v,C,q,wx,wy))
        if check and expected:
            U=(cut(l,e,q,v)*T)*(12 if q==3 else 1)
            if not U.is_zero():
                Z0.append(Residues(k,j,d,ax,ay,m,v,U,q,wx,wy))
    count=k*wx+j*wy-(k*ax+j*ay-2*d)-1
    assert count>=1
    total=sum(r.dim for r in R)
    assert total==dim_x+dim_y
    assert total>=expected
    rk=0;used=0
    for it in range(maxiter):
        if total-rk==expected:break
        X,Y=points(k,j,it)
        F=[r.values(X,Y) for r in R]
        if not it and Z0:
            S=[r.values(X,Y) for r in Z0]
            assert all(sum(row[i] for row in entry)%P==0 for entry in zip(*S) for i in range(expected))

        for entry in zip(*F,strict=True):
            M.append(sum(entry,[]))
        rk=Mod(M,P).rank()
        used=it+1
    out('case',*case,int(gate),'nx,ny,c,n,r,h',dim_x,dim_y,count,used,rk,total-rk)
    assert total-rk==expected, (case,total-rk,expected)
    return expected
