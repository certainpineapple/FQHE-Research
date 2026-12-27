"""Formal B rows, one-suffix expansion. No orbital cutoff. A row (r,a) means d^r z^a."""
from functools import lru_cache
from itertools import product
from collections import defaultdict
from math import comb
import numpy as np
@lru_cache(None)
def delta(k):
    return sum([-2,-1,-1][:k]+[j//3-1 for j in range(3,k)])
def sk(k):
    return k*(k-1)+delta(k)
def bk(k):
    p=(k+2)//3
    return 3*comb(k,2)+3*p*p-(2*k+1)*p
def be(k):
    return bk(k)-sk(k)
@lru_cache(None)
def inc(k,e):
    # all k distinctly increasing nonnegative exponents of sum binom(k,2)+e
    if k==0:return ((),) if e==0 else ()
    if e<0:return ()
    return tuple((u,)+tuple(x+u+1 for x in v)
                 for u in range(e//k+1)for v in inc(k-1,e-u*k))
@lru_cache(None)
def labels(k,e):
    out=[]
    for a in range(k+1):
        for b in range(k+1-a):
            c=k-a-b
            e0=e+delta(k)+b+2*c-comb(a,2)-comb(b,2)-comb(c,2)
            for i in range(e0+1):
                for j in range(e0-i+1):
                    out.extend(product(inc(a,i),inc(b,j),inc(c,e0-i-j)))
    return tuple(out)
@lru_cache(None)
def idmap(k,e):
    return {x:i for i,x in enumerate(labels(k,e))}
def sl(m,x,r):
    return m[:r]+(x,)+m[r+1:]
@lru_cache(None)
def strips(a):
    # wedge(1+t S). Shifts of 1 must be suffixes inside consecutive strings
    if not a:return (((),0),)
    v=[]
    for b,j in strips(a[:-1]):
        if not b or b[-1]<a[-1]:v.append((b+(a[-1],),j))
        v.append((b+(a[-1]+1,),j+1))
    return tuple(v)
@lru_cache(None)
def wedges(a):
    u=defaultdict(int)
    for b,i in strips(a):
        for c,j in strips(b):
            u[c,i+j]+=(-1)**(i+j)
    U=[[]for _ in range(2*len(a)+1)]
    for (a,l),c in u.items():
        if c: U[l].append((a,c))
    return U
@lru_cache(None)
def wedge3(t,d):
    if d==0:return ((t,1),)
    if d<0:return ()
    A,B,C=map(wedges,t)
    return [((x,y,z),a*b*c)
            for i in range(max(0,d-len(B)-len(C)+2),min(len(A),d+1))
            for j in range(max(0,d-i-len(C)+1),min(len(B),d-i+1))
            for x,a in A[i]for y,b in B[j]for z,c in C[d-i-j]]
def shifts(k,e,cap):
    # M[f] contains edges from previous excess f to current e.
    T=[[]for _ in range(cap+1)]
    J=[]
    for dst,t in enumerate(labels(k,e)):
        idx=0
        for r,vals in enumerate(t):
            for j,a in enumerate(vals):
                if a and (not j or vals[j-1]+1<a) and e>0:
                    new=sl(t,vals[:j]+(a-1,)+vals[j+1:],r)
                    J.append((dst,idmap(k,e-1)[new],a))
                er=e+delta(k)-delta(k-1)-(a-r)
                sg=(-1)**(k-idx-1)
                idx+=1
                if er>cap:continue
                assert er>=0
                b=sl(t,vals[:j]+vals[j+1:],r)
                for f in range(er,cap+1):
                    x=sk(k)+e-sk(k-1)-f
                    if x<0:break
                    w=(1 if not r else x+1 if r==1 else (x+1)*(x+2))*sg
                    for t1,v in wedge3(b,f-er):
                        T[f].append((dst,idmap(k-1,f)[t1],w*v))
    return [np.array(x,dtype=np.int32).reshape(-1,3)for x in T],np.array(J,dtype=np.int32).reshape(-1,3)
def exact_row(exps):
    # Evaluate at any set of integer exponents. Python long integers throughout
    x=np.array([1],object)
    d=0
    for k,a in enumerate(exps,1):
        d+=a
        e=d-sk(k)
        if e<0:return np.zeros(len(labels(len(exps),sum(exps)-sk(len(exps)))),object)
        f=d-a-sk(k-1)
        T,J=shifts(k,e,f)
        y=np.zeros(len(labels(k,e)),object)
        for i,j,c in T[f]:y[i]+=int(c)*x[j]
        x=y
    return x
if __name__=="__main__":
    import time,sys
    n=int(sys.argv[1]);e=int(sys.argv[2]);t=time.perf_counter()
    T,J=shifts(n,e,e)
    print('delta',delta(n),'n',n,'s',sk(n),'L',bk(n),'B',be(n),'dim',len(labels(n,e)))
    print('T',[len(u)for u in T],'d',len(J),'sec',time.perf_counter()-t,wedge3.cache_info())
