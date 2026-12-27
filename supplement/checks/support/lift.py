"""Compute successive centered elimination modules. See lift.md.
Needs python-flint, NumPy, the previous certificate, and build-mod.cmd.
All module data are over the prime field of order 65521.
"""
import sys,ctypes as ct
import numpy as np
from pathlib import Path
from time import perf_counter
from functools import cache
from itertools import combinations
from math import comb
from collections import defaultdict,Counter
from numpy.ctypeslib import ndpointer
from jets_mod import P,mons,idx,Gen,elementary,falling_jets,evalmons,mult,reduced,mat,arr
from cluster import (TABLE,EXPECTED,shift_span,pivots,Initial,divisibility,add,
                     multiply,powers)
here=Path(__file__).resolve().parent
dll=ct.CDLL(str(here/"modrows.dll"))
wptr=ndpointer(dtype=np.uint16,flags='C_CONTIGUOUS')
iptr=ndpointer(dtype=np.int32,flags='C_CONTIGUOUS')
dll.extend.argtypes=[ct.c_int]*3+[wptr,iptr,iptr,ct.c_int,wptr]
dll.extend.restype=ct.c_int
uptr=ndpointer(dtype=np.uintp,flags='C_CONTIGUOUS')
dll.compact.argtypes=[ct.c_int]*4+[uptr,uptr,iptr,wptr,iptr,iptr,ct.c_int,wptr]
dll.compact.restype=ct.c_int
start=perf_counter()
def info(*s):print(*s,'seconds',round(perf_counter()-start,2),flush=True)

def hilb(K,k,dm):
    a=(K+[0]*(dm+1))[:dm+1]
    for i in range(2,k+1):
        for d in range(i,dm+1):a[d]+=a[d-i]
    return a

class Basis:
    def __init__(self,size,dim):
        self.rows=np.zeros((dim,size),np.uint16)
        self.lead=np.full(dim,-1,np.int32)
        self.pos=np.full(size,-1,np.int32)
        self.used=0
    def add(self,a):
        if self.used==len(self.rows) or not len(a):return
        w=np.ascontiguousarray(a,dtype=np.uint16)
        assert w.ndim==2 and w.shape[1]==len(self.pos) and w.max()<P
        self.used=dll.extend(len(self.pos),len(self.rows),self.used,self.rows,self.pos,self.lead,len(w),w)
        assert 0<=self.used<=len(self.rows)
    def check(self):
        assert self.used==len(self.rows)
        assert all(self.pos[j]==i and x[j]==1 and not np.any(x[j+1:]) for i,(x,j) in enumerate(zip(self.rows,self.lead)))

class Compact:
    def __init__(self,k,d,size,dim):
        self.k=k;self.d=d
        self.lead=np.full(dim,-1,np.int32)
        self.pos=np.full(size,-1,np.int32)
        self.used=0
        self.ptrs=np.zeros(dim,np.uintp)
        self.targets=np.zeros(dim,np.uintp)
        self.lengths=np.zeros(dim,np.int32)
        self.cols={}
        self.old=[]
    def setpivot(self,i,e,j,q,row,ix):
        key=(e,q)
        if key not in self.cols:
            k=self.k
            A=offsets(k,self.d)
            M=np.concatenate([A[h]+multidx(k,e-h,q) for h in range(k)]).astype(np.int32)
            assert len(M)==len(row) and (M[1:]>M[:-1]).all() and M[-1]<len(self.pos)
            self.cols[key]=M
        M=self.cols[key]
        end=offsets(self.k,e)[i]+j
        assert row.dtype==np.uint16 and row.flags.c_contiguous
        assert row[end]==1 and M[end]==ix
        t=self.used
        self.ptrs[t]=row.ctypes.data
        self.targets[t]=M.ctypes.data
        self.lengths[t]=end+1
        self.old.append((row,M))
    def build(self):
        self.base=self.used
        self.extra=np.zeros((len(self.lead)-self.base,len(self.pos)),np.uint16)
    def add(self,a):
        if self.used==len(self.lead) or not len(a):return
        w=np.ascontiguousarray(a,dtype=np.uint16)
        assert w.ndim==2 and w.shape[1]==len(self.pos) and w.max()<P
        self.used=dll.compact(len(self.pos),len(self.lead),self.used,self.base,
                              self.ptrs,self.targets,self.lengths,self.extra,
                              self.pos,self.lead,len(w),w)
        assert 0<=self.used<=len(self.lead)
    def check(self):
        assert self.used==len(self.lead)
        assert all(self.pos[j]==i for i,j in enumerate(self.lead))
        for i,x in enumerate(self.extra):
            j=self.lead[self.base+i]
            assert x[j]==1 and not np.any(x[j+1:])
    def U(self,n):
        R=np.zeros(((self.lead<n).sum(),n),np.int64)
        for i,j in enumerate(np.flatnonzero(self.lead<n)):
            if j>=self.base:
                R[i]=self.extra[j-self.base,:n]
            else:
                a,b=self.old[j]
                m=self.lengths[j]
                R[i,b[:m]]=a[:m]
        return R

def seeds(k=8,dm=32):
    target=hilb(TABLE[k],k,dm)
    G=Gen(k,dm)
    known={}
    out=defaultdict(list)
    ini=Initial(k,[0])
    for d in range(dm+1):
        R=shift_span(k,d,known)
        b=Basis(R.shape[1],target[d])
        b.add(R)
        old=b.used
        assert old==len(R)
        if old<target[d]:
            for block in G.cols(d):
                b.add(block)
                if b.used==target[d]:break
        b.check()
        known[d]=b.rows.astype(np.int64)
        ini.add_mons(0,[mons(k,d)[i] for i in b.lead])
        if old<b.used:
            info('seed',k,d,b.used,'fresh',b.used-old)
            out[d].extend(known[d][old:])
    assert add([1],ini.num(),-1)==TABLE[k]
    return out

@cache
def dim(k,d):
    return len(mons(k,d)) if d>=0 else 0
@cache
def offsets(k,d):
    a=[0]
    for i in range(k):
        a.append(a[-1]+dim(k,d-i))
    return a

@cache
def multidx(k,d,m):
    z=d+sum(m)
    if not m:return np.arange(dim(k,d),dtype=np.int32)
    if d<0:return np.empty(0,np.int32)
    if len(m)>1:
        return multidx(k,z-m[-1],m[-1:])[multidx(k,d,m[:-1])]
    return np.array([idx(k,z)[tuple(sorted(p+m))] for p in mons(k,d)],np.int32)

def emul(k,d,a,m):
    # a in degree d of T_k[v]/f. Multiply its columns by E_m.
    w=d+sum(m)
    A=offsets(k,d);B=offsets(k,w)
    x=np.zeros((len(a),B[-1]),a.dtype)
    for i in range(k):
        x[:,B[i]+multidx(k,d-i,m)]=a[:,A[i]:A[i+1]]
    return x

def vmul(k,d,a):
    A=offsets(k,d);B=offsets(k,d+1)
    w=np.zeros((len(a),B[-1]),np.int64)
    w[:,B[1]:]=a[:,:A[-2]]
    for i in range(2,k+1):
        w[:,B[k-i]+multidx(k,d-k+1,(i,))]+=(-1)**(i+1)*a[:,A[-2]:]
    return w%P

@cache
def translate(k,m):
    # v=x_k, xi_i=x_i+v/(k-1) for i<k; restore centered elementary products.
    if not m:return np.array([[1]],np.int64)
    j=m[-1];a=m[:-1];d=sum(a)
    x=translate(k,a).astype(np.int64)
    f=pow(k-1,-1,P)
    z=np.zeros((1,offsets(k,d+j)[-1]),np.int64)
    for i in range(j,-1,-1):
        if i!=1:
            c=sum(comb(k-1-r,j-r)*pow(f,j-r,P)*(-1)**(r-i) for r in range(i,j+1))%P
            if c:z+=c*(emul(k,d+j-i,x,(i,)) if i else x)
        if i:x=vmul(k,d+j-i,x)
    return (z%P).astype(np.uint16)

def transforms(k,seed):
    out=defaultdict(list)
    for d,rows in seed.items():
        Z=np.vstack([translate(k,m) for m in mons(k-1,d)])
        translate.cache_clear()
        assert len(mons(k-1,d))*P**2<2**52
        B=(np.array(rows,dtype=np.float64)@Z.astype(np.float64)).astype(np.int64)%P
        del Z
        for i in range(k):
            out[d+i].append(B.astype(np.uint16))
            if i+1<k:B=vmul(k,d+i,B)
        info('converted',k,d,len(rows))
    return out

def lcmquot(x,y):
    a,b=Counter(x),Counter(y)
    C=a|b
    return sum(C.elements()),tuple((C-a).elements()),tuple((C-b).elements())

class Module:
    def __init__(self,k,seed,table,dm):
        self.k=k
        self.monomials=[[] for i in range(k)]
        self.pairs=defaultdict(list)
        self.L=Initial(k,range(1,k))
        self.U=Initial(k,[0])
        self.x=transforms(k,seed)
        self.target=np.cumsum(hilb(table,k-1,dm)).tolist()
        self.dm=dm
    def push(self,d,j,row):
        k=self.k
        A=offsets(k,d)
        i=next(a for a in range(k) if j<A[a+1])
        m=mons(k,d-i)[j-A[i]]
        assert row[j]==1
        y=(m,d,row)
        if i:self.L.add_mons(i,[m])
        else:self.U.add_mons(i,[m])
        for z in self.monomials[i]:
            D,m1,m2=lcmquot(m,z[0])
            if i+D<=self.dm:self.pairs[i+D].append((y,m1,z,m2))
        self.monomials[i].append(y)
    def calc(self,d):
        k=self.k
        A=offsets(k,d)
        n=A[-1];ng=self.target[d]
        if ng==0:return np.empty((0,A[1]),np.int64)
        compact=n*ng>630000000 or '--compact' in sys.argv
        b=Compact(k,d,n,ng) if compact else Basis(n,ng)
        # Pivots supplied by monomial multiples, no elimination needed.
        for i,block in enumerate(self.monomials):
            for m,e,row in block:
                J=idx(k,e-i)[m]
                for q in mons(k,d-e):
                    ix=A[i]+multidx(k,e-i,q)[J]
                    if b.pos[ix]>=0:continue
                    t=b.used
                    b.pos[ix]=t;b.lead[t]=ix
                    if compact:b.setpivot(i,e,J,q,row,ix)
                    else:
                        # Only the lower v powers can occur.
                        for h in range(i+1):
                            w=offsets(k,e)
                            b.rows[t,A[h]+multidx(k,e-h,q)]=row[w[h]:w[h+1]]
                    b.used+=1
        base=b.used
        if compact:b.build()
        new=0;ntry=0
        for a in self.x.pop(d,[]):
            b.add(a)
        new=b.used-base
        blocks=self.pairs.pop(d,[])
        if b.used<ng:
            for (u,f,v,g) in blocks:
                x=emul(k,u[1],u[2][None,:],f).astype(np.int32)
                y=emul(k,v[1],v[2][None,:],g)
                b.add((x-y)%P)
                ntry+=1
                if b.used==ng:break
        if b.used!=ng:raise AssertionError(('relations',k,d,b.used,ng))
        b.check()
        if compact:
            for j in range(base,ng):self.push(d,b.lead[j],b.extra[j-base].copy())
            R=b.U(A[1])
        else:
            for j in range(base,ng):self.push(d,b.lead[j],b.rows[j].copy())
            R=b.rows[b.lead<A[1],:A[1]].astype(np.int64)
        info('module',k,d,'rank',ng,n,'new',ng-base,'from seeds',new,'pairs',ntry,len(blocks),'U',len(R))
        return R

def test(k,dm):
    z=seeds(k-1,EXPECTED[k-1][0])
    g=Module(k,z,TABLE[k-1],dm)
    for d in range(dm+1):
        R=g.calc(d)
        if len(R) and '--cache' in sys.argv:
            np.save(here/f'trial-{k}-{d}.npy',R.astype(np.uint16))
        if k in EXPECTED:
            assert len(R)==hilb(TABLE[k],k,dm)[d]+dict(EXPECTED[k][3]).get(d,0)
        v=add(add(g.U.num(),g.L.num()),multiply(add([1],TABLE[k-1],-1),[1]*k),-1)
        if v==[0]:
            print("module complete",k,d,g.U.count(),g.L.count(),flush=True)
            print('U numerator',g.U.num(),flush=True)
            break

if __name__=='__main__':
    if not __debug__:raise RuntimeError('run without -O')
    test(*map(int,sys.argv[1:3]))
