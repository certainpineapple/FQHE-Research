"""Rational residue equations with one or two translation-invariant inputs.

No dimension estimates from truncated row reductions are passed to a parent.
The full columns and equations of each child are copied into every test.
A column for a first derivative is lifted by the weighted mean of the
remaining variables.  Other lower components use the known determinant image.
"""
from functools import cache,lru_cache
from math import prod
from jets import s,size,Z,labels,sign,index,stack,image,deriv
from hermite_cert import (source,Residues,quotient,P,Mod,points,dim,out)

@cache
def times_p1(l,e):
    """Left multiplication by p1 on the right-ordered formal columns."""
    U=Z(size(l,e+1),size(l,e))
    dest=index(l,e+1)
    for i,S in enumerate(labels(l,e)):
        for a,(d,r) in enumerate(S):
            for h,z in ((r,1),(r-1,-r)):
                v=(d+1,h)
                if z and v not in S:
                    T=S[:a]+(v,)+S[a+1:]
                    U[dest[tuple(sorted(T))],i]+=z*sign(T)
    return U

@cache
def invariant(k,j,e,gate):
    """Integer basis representatives of the translation-invariant image."""
    l=k+3*j
    R=image(k,j,e)
    rows=[Z(0,R.ncols())]
    if gate and k>=3:
        rows.append(image(k-3,j+1,e))
    if e:
        rows.append(image(k,j,e-1)*deriv(l,e))
    T=quotient(R,stack(*rows))
    assert T.ncols()==dim(k,j,e,gate)-dim(k,j,e-1,gate)
    return T

def lifted(k,j,v,w,h,gate):
    """Terms p1^a times an invariant component, a >= h."""
    l=k+3*j
    rows=[Z(0,size(l,v))]
    for a in range(h,min(w,v+1)):
        T=invariant(k,j,v-a,gate)
        if not T.ncols():
            continue
        for e in range(v-a,v):
            T=times_p1(l,e)*T
        rows.append(T.transpose())
    return stack(*rows).transpose()

class Family:
    def __init__(self,test,name,case,sets,Hx=(),Hy=(),gate=True):
        self.case=case
        self.name=name
        self.gate=gate
        k,j,d,ax,ay,wx,wy=case
        self.k=k
        self.j=j
        l=k+3*j
        self.t=t=s(l)+d-s(k)
        A=ax+4*j
        B=ay+4*(l-3)
        self.ex=A-wx
        self.ey=B-wy
        p=k*ax+j*ay-2*d
        W=k*wx+j*wy
        self.c=W-p-1
        assert p>=0 and self.c>=0 and 0<=wx<=A+1 and 0<=wy<=B+1
        assert (sets==0)==(self.c==0)
        self.sign=(-1)**(k*A+j*B+t+W-1)
        self.ordinary=[]
        self.kids=[]
        self.local=0
        for q,w,cap,kids in ((1,wx,A,Hx),(3,wy,B,Hy)):
            assert len(kids)<=min(w,2)
            if not w:
                continue
            n=k-int(q==1)
            u=j-int(q==3)
            m=cap-w+1
            v=t-m-s(l-q)
            assert v>=0 and n>=1
            if not kids:
                test.need(n,u,v,gate)
                e,T=source(k,j,d,ax,ay,m,q,gate)
                assert v==e
            else:
                # H = H_0 + mean H_1 + ... . Only lower components
                # already certified for the remaining group may be lifted.
                for a,H in enumerate(kids):
                    assert H.case[:3]==(n,u,s(n)+v-a)
                    assert not H.gate or gate
                    self.kids.append((q,a,m,H))
                if len(kids)<w:
                    test.need(n,u,v-len(kids),gate)
                T=lifted(n,u,v,w,len(kids),gate)
            if T.ncols():
                self.ordinary.append(Residues(k,j,d,ax,ay,m,v,T,q,wx,wy))
                self.local+=T.ncols()
        self.width=self.local+sum(H.width for q,a,m,H in self.kids)
        self.constraints=[]
        i=self.local
        for q,a,m,H in self.kids:
            for row in H.constraints:
                self.constraints.append([0]*i+row+[0]*(self.width-i-H.width))
            i+=H.width
        assert i==self.width
        for i in range(sets):
            x,y=points(k,j,i)
            self.constraints.extend(self.rows(tuple(x),tuple(y),0))
        self.rank=Mod(self.constraints,P).rank() if self.constraints else 0
        self.left=self.width-self.rank
        out('family',name,*case,int(gate),'children',
            ','.join(H.name for q,a,m,H in self.kids) or '-',
            'local,c,n,total,rank,left',self.local,self.c,sets,self.width,self.rank,self.left)

    @lru_cache(maxsize=3500)
    def at(self,X,Y):
        row=self.rows(X,Y,1)[self.c]
        return tuple(self.sign*a%P for a in row)

    def value(self,X,Y):
        # Normalize the first two distinct positions to 1 and 2.
        # Translation invariance and homogeneity justify this choice
        # on every true solution, independently of the sampled equations.
        Z0=X+Y
        b=(Z0[1]-Z0[0])%P
        c=(Z0[0]-b)%P
        inv=pow(b,-1,P)
        norm=lambda V:tuple((x-c)*inv%P for x in V)
        row=self.at(norm(X),norm(Y))
        d=pow(b,self.t,P)
        return [d*a%P for a in row]

    def child(self,X,Y,length,q,a,m,H):
        res=[[0]*H.width for _ in range(length)]
        for xi in (X if q==1 else Y):
            x=[u-xi for u in X if u!=xi]
            y=[v-xi for v in Y if v!=xi]
            M=prod(pow(v,self.ex,P) for v in x)*prod(pow(v,self.ey,P) for v in y)%P
            U=tuple(pow(v,-1,P) for v in x)
            V=tuple(pow(v,-1,P) for v in y)
            if not a:
                base=H.value(U,V)
            else:
                assert a==1
                # For this first jet retain the original coordinates.
                r0,r1=H.rows(U,V,2)[H.c:]
                u=(sum(U)+3*sum(V))*pow(len(U)+3*len(V),-1,P)%P
                shift=((self.ex-H.ex)*sum(U)+(self.ey-H.ey)*sum(V))%P
                inv=pow(m+1,-1,P)
                base=[H.sign*(u*x+inv*(y-shift*x))%P for x,y in zip(r0,r1)]
                slope=[H.sign*inv*x%P for x in r0]
            c=1
            prev=0
            for h,row in enumerate(res):
                z=(h*prev)%P
                if a:
                    for i,b in enumerate(base):
                        row[i]+=M*(c*b+z*slope[i])
                else:
                    for i,b in enumerate(base):
                        row[i]+=M*c*b
                prev,c=c,c*xi%P
        return [[v%P for v in row] for row in res]

    def rows(self,X,Y,extra):
        assert len(X)==self.k and len(Y)==self.j and len(set(X+Y))==self.k+self.j
        lines=[L.values(list(X),list(Y),lead=extra) for L in self.ordinary]
        lines.extend(self.child(X,Y,self.c+extra,*kid) for kid in self.kids)
        ans=[sum(block,[]) for block in zip(*lines,strict=True)]
        assert len(ans)==self.c+extra and all(len(r)==self.width for r in ans)
        return ans
