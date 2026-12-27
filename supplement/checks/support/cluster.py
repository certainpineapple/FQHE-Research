"""Finite Hilbert upper bounds for every degree, k=4..8. Run cluster_exact.py
as well to verify the characteristic-zero lower bounds at the exceptions."""
from jets_mod import (P,mons,idx,restrict,Gen,reduced,null)
from functools import cache
from pathlib import Path
import json
from time import perf_counter
import numpy as np
import sys
from poles import add,multiply,factor,trim

TABLE=json.loads(Path(__file__).with_name("local_K.json").read_text(encoding="utf8"))
EXPECTED={4:(4,3,3,[(0,1)]),5:(10,8,7,[(4,1),(5,1)]),
          6:(15,15,32,[(10,2),(11,1)]),
          7:(22,36,101,[(16,1),(17,2),(18,4)]),
          8:(32,89,332,[(26,7),(27,6),(28,2)])}

def powers(k,m):
    return tuple(m.count(j) for j in range(2,k+1))

def reduce_monideal(A):
    L=[]
    for a in sorted(set(A),key=sum):
        if not any(all(y<=x for x,y in zip(a,b)) for b in L):
            L.append(a)
    return tuple(sorted(L))


@cache
def numerator(A):
    if not A:return [1]
    if not any(A[0]):return [0]
    # Inclusion-exclusion via the exact sequence for colon by one variable.
    n=len(A[0])
    j=max(range(n),key=lambda i:sum(int(a[i]>0) for a in A))
    B=reduce_monideal(tuple(a for a in A if not a[j]))
    C=reduce_monideal(tuple(a[:j]+(max(a[j]-1,0),)+a[j+1:] for a in A))
    return add(multiply(numerator(B),factor(j+2)),[0]*(j+2)+numerator(C))


class Initial:
    def __init__(self,k,labels):
        self.k=k
        self.G={i:[] for i in labels}
    def add_mons(self,i,block):
        old=len(self.G[i])
        self.G[i]=list(reduce_monideal(self.G[i]+[powers(self.k,m) for m in block]))
        return len(self.G[i])-old
    def num(self):
        q=[0]
        for i,L in self.G.items():
            q=add(q,[0]*i+numerator(tuple(L)))
        return q
    def count(self):
        return sum(map(len,self.G.values()))


def pivots(M):
    if not len(M):return []
    return list(np.argmax(M!=0,axis=1))


def shift_span(k,d,previous):
    space=[]
    for i in range(2,min(d,k)+1):
        rows=previous[d-i]
        if len(rows):
            X=np.zeros((len(rows),len(mons(k,d))),np.int64)
            X[:,[idx(k,d)[tuple(sorted(a+(i,)))] for a in mons(k,d-i)]]=rows
            space.append(X)
    if not space:return np.empty((0,len(mons(k,d))),np.int64)
    return reduced(np.vstack(space))


class Restriction:
    def __init__(self,k,prev):
        self.k=k
        self.dual=prev
        self.cache={}
    def block(self,d,e):
        # All v^(d-e) terms in T_{k-1}/I times v, evaluated against
        # a basis of the dual of the surviving quotient in degree e.
        if d<e:return np.zeros((len(self.dual[e]),0),np.int64)
        key=(d,e)
        if key not in self.cache:
            if not len(self.dual[e]) or not mons(self.k,d):
                return np.zeros((len(self.dual[e]),len(mons(self.k,d))),np.int64)
            w=np.array([[restrict(self.k,a).get(x,0) for a in mons(self.k,d)]
                        for x in mons(self.k-1,e)],np.int64)
            self.cache[key]=self.dual[e]@w%P
        return self.cache[key]
    def arrays(self,d):
        k=self.k
        return np.vstack([np.hstack([self.block(d-i,e) if e<=d-i
                                else np.zeros((len(self.dual[e]),len(mons(k,d-i))),np.int64)
                                for i in range(min(k,d+1))]) for e in range(d+1)])
    def compute(self,d,lead):
        k=self.k
        matrix=self.arrays(d)
        L=reduced(matrix)
        assert len(L)==matrix.shape[0]
        which=set(pivots(L))
        at=0
        for i in range(min(k,d+1)):
            m=mons(k,d-i)
            if i:
                lead.add_mons(i,[q for h,q in enumerate(m) if at+h not in which])
            at+=len(m)
        r=matrix[:,:len(mons(k,d))]
        return r, sum(j<r.shape[1] for j in which)


def divisibility(f,k):
    """Test exact divisibility by product (1-q^i), i=2..k."""
    f=list(f)
    for i in range(2,k+1):
        if f==[0]:return [0]
        for j in range(i,len(f)):f[j]+=f[j-i]
        if any(f[-i:]):return None
        f=trim(f[:-i] or [0])
    return f


def calc(K,dm,verbose=False):
    start=perf_counter()
    H={d:np.empty((0,len(mons(3,d))),np.int64) for d in range(dm+1)}
    Kprev=[0]
    for k in range(4,K+1):
        prev=Restriction(k,H)
        lead=Initial(k,range(1,k))
        I=Initial(k,[0])
        gen=Gen(k,dm)
        D={}
        N={}
        ncol=0
        steady=False
        gapped=[]
        for d in range(dm+1):
            if steady:
                matrix=np.vstack([prev.block(d,e) for e in range(d+1)])
                N[d]=reduced(matrix)
                continue
            matrix,dim=prev.compute(d,lead)
            n=len(mons(k,d))
            hi=n-dim
            R=shift_span(k,d,D)
            if len(R)<hi:
                for batch in gen.cols(d):
                    ncol+=len(batch)
                    R=reduced(np.vstack((R,batch)))
                    if len(R)>=hi:break
            assert len(R)<=hi and not np.any(matrix@R.T%P),(k,d)
            if hi>len(R):gapped.append((d,hi-len(R)))
            N[d]=null(R)
            D[d]=R
            Rrev=reduced(R[:,::-1])
            I.add_mons(0,[mons(k,d)[-1-i] for i in pivots(Rrev)])
            L=lead.num(); Rnum=I.num()
            T=add(add(Rnum,L),multiply(Kprev,[1]*k),-1)
            A=divisibility(T,k)
            if verbose or d%5==0 or A is not None:
                print(k,d,'dim',dim,'I',len(R),hi,'ng',I.count(),lead.count(),
                      'cols',ncol,'num',len(T),'A',A,'time',round(perf_counter()-start,2),flush=True)
            if A is not None and len(A)<=d+1:
                assert [(j,c) for j,c in enumerate(A) if c]==gapped
                if k in EXPECTED:
                    assert (d,I.count(),lead.count(),gapped)==EXPECTED[k]
                    assert add([1],Rnum,-1)==TABLE[k]
                print('finite',k,d,'Q upper',gapped,flush=True)
                print('R numerator',Rnum,'coker',L,flush=True)
                Kprev=Rnum
                steady=True
                if k==K:return
        assert steady,k
        H=N
        del gen,prev
        restrict.cache_clear()


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Do not use -O")
    assert all(P%i for i in range(2,257))
    calc(8,32,verbose="--verbose" in sys.argv)
