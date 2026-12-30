"""Low-memory replay of joint probe ranks. Uses the original deletion
matrix lin and triple trip, reimplements the filtering and exact joint row
certification. Extra outputs include rank evidence needed at the Z0 base.
"""
from functools import lru_cache
from math import ceil
import mix as m
from flint import fmpz_mat as mat,nmod_mat
from localspace import labels,base,prime
import psutil,time,gc,sys
t0=time.time()
def status(*a):
    print(int(time.time()-t0),psutil.Process().memory_info().rss//2**20,'MiB',*a)
def sub(A,I=None,J=None):
    if I is None:I=range(A.nrows())
    if J is None:J=range(A.ncols())
    B=mat(len(I),len(J))
    for r,i in enumerate(I):
        for c,j in enumerate(J):
            x=A[i,j]
            if x:B[r,c]=x
    return B
def cat(blocks,cols):
    M=mat(sum(a.nrows() for a in blocks),cols)
    row=0
    for a in blocks:
        assert a.ncols()==cols
        for i in range(a.nrows()):
            for j in range(cols):
                x=a[i,j]
                if x:M[row,j]=x
            row+=1
    return M
def piv(A):
    if not A.ncols() or not A.nrows():return []
    F,r=nmod_mat(A,prime).rref()
    J=[];j=0
    for i in range(r):
        while not F[i,j]:j+=1
        J.append(j);j+=1
    return J
def compress(A):
    # Confirm that *every* skipped row is dependent over Q.
    I=piv(A.transpose())
    if len(I)==A.nrows():return A
    B=sub(A,I)
    if len(I)==A.ncols():return B
    if not I:assert A.is_zero();return B
    J=piv(B)
    K=sorted(set(range(A.ncols()))-set(J))
    if len(J)>=200:status('exact',A.nrows(),A.ncols(),'pivot',len(I))
    C=sub(B,None,J)
    X,d=C.solve(sub(B,None,K)).numer_denom()
    active=sorted(set(range(A.nrows()))-set(I))
    for i in range(0,len(active),180):
        ii=active[i:i+180]
        assert sub(A,ii,J)*X==d*sub(A,ii,K)
    return B

def asrow(A,k,e,kind,excess):
    if kind==3:op=m.trip
    else:op=lambda k,e,x,s:m.lin(k,e,x,s,2)
    half=A.ncols()//2
    n=len(labels(k,e))
    B=mat(A.nrows(),2*n)
    for ix,s in enumerate('DJ'):
        C=op(k,e,excess,s)
        T=sub(A,None,range(ix*half,(ix+1)*half))*C
        for i in range(T.nrows()):
            for j in range(n):
                x=T[i,j]
                if x:B[i,ix*n+j]=x
        del T
        if m.retained.cache_info().currsize>4000 or m.lin.cache_info().currsize>16:m.cleanup()
    return B

@lru_cache(None)
def joint(k,e,j):
    n=2*len(labels(k,e));d=base(k)+e
    if d<0:return mat(0,n)
    if k==1:return mat([[int(t[0][1]==0) for t in labels(k,e)]*2])
    if j and k==3 and not d:return joint(k,e,0)
    smalls=[]
    if e and d:smalls.append(asrow(joint(k,e-1,j),k,e,1,-1))
    if k!=3 or j==0:
        for group in ([1,3] if 0<3*j<k else [3] if j else [1]):
            d0=max(0,base(k-group))
            for u in range(d0,d-ceil(2*group*d/k)+1):
                h=u-base(k-group)
                G=joint(k-group,h,j-int(group==3))
                if G.nrows():smalls.append(asrow(G,k,e,group,h))
    A=cat(smalls,n)
    del smalls
    if n>350:status('building',k,e,j,A.nrows(),n)
    B=compress(A)
    if n>350:status('certified',k,e,j,B.nrows(),n)
    return B
def verify():
    for k,v in [(6,14),(7,19),(8,28),(9,38),(10,50)]:
        for d in range(base(k),v):
            e=d-base(k)
            A=joint(k,e,0);B=joint(k,e,1)
            M=A.nrows()
            if (k,d)==(6,12):
                assert B.nrows()==M-1
            elif (k,d)==(6,13):
                assert len(piv(cat([B,asrow(joint(k,e-1,0),k,e,1,-1)],A.ncols())))==M
            else:assert B.nrows()==M
            print('pure Z0',k,d,'joint, triple',M,B.nrows())
    for k,floor in [(6,12),(7,19),(8,28),(9,37)]:
        for d in range(base(k),floor):
            e=d-base(k); l=k+3
            assert joint(l,e,1).nrows()==joint(l,e,2).nrows()
            print('one-center gate',k,d,joint(l,e,1).nrows())
    C=joint(10,4,0)
    assert C.nrows()==426
    E=joint(10,4,1)
    V=[E,asrow(joint(10,3,0),10,4,1,-1)]
    J=piv(C)
    assert len(J)==426
    for s in range(2):
        k=range(261*s,261*(s+1))
        r=compress(sub(C,None,k)).nrows()
        h=len(piv(sub(E,None,k)))
        print('D/J single-side triple rank',s,r,h)
        assert r==h
    def restricted(l,e,cap,keep,threshold):
        if l==keep:return joint(l,e,0)
        v=base(l)+e
        out=[]
        for i in range(min(cap,v-base(l-1)),(v-threshold)//(l-keep),-1):
            u=v-i-base(l-1)
            F=restricted(l-1,u,i,keep,threshold)
            if F.nrows():out.append(asrow(F,l,e,1,u))
        return cat(out,2*len(labels(l,e)))
    for keep,tgt,left in [(10,0,17),(9,39,11),(8,29,7),(7,21,5),(6,14,5)]:
        if keep<10:V.append(restricted(10,4,50,keep,tgt))
        X=cat(V,522)
        val=426-len(piv(X))
        print('through',keep,'residual mod',val,'total rows',X.nrows())
        assert val==left
    A=sub(X,None,J)
    assert compress(A).nrows()==421
    print('Exact joint rank, constraints, retained dimensions',C.nrows(),421,5)
if __name__=='__main__':verify()
