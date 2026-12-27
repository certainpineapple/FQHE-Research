"""Highest weights for one high CF and h+1 holes. V_d has spin d/2.
Use unnormalized polynomial orbital z^i within each SU(2) chain.
The corresponding hole is the dual basis vector (including the Hodge sign).
"""
from math import comb, factorial as fac, gcd, lcm
from functools import cache
from itertools import combinations
from pathlib import Path
import sys,os
sys.path.insert(0,str(Path(__file__).parent/'deps'))
import numpy as np
from flint import fmpz_mat,nmod_mat
from fractions import Fraction as Q

def prim(v):
    u=[int(x) for x in v]
    g=gcd(*u) or 1
    return [a//g for a in u]

def nullrows(A,q=None):
    K,r=A.nullspace()
    if r==0:
        return np.empty((0,A.ncols()),np.int64 if q else object)
    K=K.transpose().tolist()[:r]
    return np.array([[int(x) for x in row] for row in K] if q else [prim(row) for row in K],
                 np.int64 if q else object)

def matrix(A,q=None):
    b=[int(v) for v in A.flat]
    return nmod_mat(*A.shape,b,q) if q else fmpz_mat(*A.shape,b)

def fall(n,j):
    if j<0 or j>n:return 0
    return comb(n,j)*fac(j)

@cache
def cfweight(P,m,l,k,j):
    """D_{l,k}(z^j) = return value times z^{j+k-l}."""
    if not 0<=k<=m+2*l or not 0<=j<=P or not 0<=j+k-l<=P+m:
        return Q(0)
    return sum((Q((-1)**a*comb(l,a)*fall(k,a)*fall(P-l+a,a)*fall(j,l-a),fall(m+2*l,a))
                for a in range(max(0,l-j),min(k,l)+1)),Q(0))

class Spin:
    def __init__(self,n,L,q=None,holes0=None,highmax=None,low=2):
        self.n=n
        self.N=N=2*n
        self.m=m=n-1
        self.P=P=2*(N-1)
        self.F=P+m
        self.L=L
        self.q=q
        self.dtype=np.int64 if q else object
        self.orbs=o=tuple((l,i) for l in (0,1) for i in range(m+2*l+1))
        self.H=H=tuple(t for t in combinations(range(len(o)),3) if holes0 is None or
                     sum(1 for h in t if o[h][0]==0)==holes0)
        self.shifts=ds=np.array([(m+sum(2*(o[j][1]-o[j][0])-m for j in t))//2-L for t in H])
        self.rr=[(d,np.flatnonzero(ds==d).tolist()) for d in sorted(set(ds))]
        self.ix=ix={t:j for j,t in enumerate(H)}
        self.moves=mv={}
        # -E on dual holes sends the label i to i+1 with coefficient i+1.
        for d,ids in self.rr:
            nxt=np.flatnonzero(ds==d+1).tolist()
            lookup={tuple(H[j]):a for a,j in enumerate(nxt)}
            A=np.zeros((len(ids),len(nxt)),dtype=self.dtype)
            for a,r in enumerate(ids):
                for k,j in enumerate(H[r]):
                    l,i=o[j]
                    if i==m+2*l or j+1 in H[r]:continue
                    y=H[r][:k]+(j+1,)+H[r][k+1:]
                    A[a,lookup[y]]=i+1
            mv[d]=A
        self.cols=cols={}
        self.joints=[]
        self.mult=mult={}
        self.size=0
        for l in range(low,min(P,highmax if highmax is not None else n+L)+1):
            if -l not in mv:continue
            W=np.identity(mv[-l].shape[0],dtype=self.dtype)
            chain=[]
            for k in range(m+2*l+1):
                d=k-l
                if d not in mv:
                    assert W.shape[1]==0
                    break
                chain.append((d,W))
                W=W@mv[d]
                if q:W=W*pow(k+1,-1,q)%q
                else:W=W//(k+1)
            if W.shape[1]:
                basis=nullrows(matrix(W.T,q),q)
            else:basis=np.identity(mv[-l].shape[0],dtype=self.dtype)
            r=basis.shape[0]
            assert r==mv[-l].shape[0]-W.shape[1]
            mult[l]=r
            if r==0:continue
            G=np.zeros((r,len(H)),dtype=self.dtype)
            for d,mat in chain:
                T=basis@mat
                G[:,ds==d]=T%q if q else T
            cols[l]=G
            self.joints.extend([l]*r)
            self.size+=r
        self.blocks={}
        for d,indices in self.rr:
            pos=[];data=[]
            offset=0
            for l,C in self.cols.items():
                r=len(C)
                if -l<=d<=m+l:
                    pos.extend(range(offset,offset+r))
                    data.append(C[:,indices])
                offset+=r
            if pos:
                self.blocks[d]=(np.array(indices),np.array(pos),np.vstack(data))
    def num(self,x):
        return int(x.numerator)*pow(int(x.denominator),-1,self.q)%self.q if self.q else x
    @cache
    def weight(self,l,d,j):
        return self.num(cfweight(self.P,self.m,l,d+l,j))
    def high(self,jset):
        # shape (#input multiplets,#t values). For a given d, t=j=power on input.
        return {d:np.array([[self.weight(self.joints[row],d,j) for j in jset(d)] for row in pos],dtype=self.dtype)
                for d,(ids,pos,C) in self.blocks.items()}
    def describe(self):
        return (self.n,self.L,self.size,self.mult)
    def check(self):
        for l,S in self.cols.items():
            for d,ids in self.rr:
                A=S[:,ids]@self.moves[d]
                if d+l+1!=0:A-=(d+l+1)*S[:,self.shifts==d+1]
                if self.q:A%=self.q
                assert not A.any()
            assert matrix(S,self.q).rank()==len(S)
        for l in self.cols:
            for k in range(self.m+2*l+1):
                for j in range(0,self.P+1):
                    d=k-l
                    assert (j+d)*cfweight(self.P,self.m,l,k,j)-j*cfweight(self.P,self.m,l,k,j-1)==k*cfweight(self.P,self.m,l,k-1,j)
if __name__=='__main__':
    for n,L in [(4,0),(4,2),(6,2),(8,4)]:
        for p in (None,1000003):
            s=Spin(n,L,p)
            print(s.describe(),flush=True)
            s.check()
