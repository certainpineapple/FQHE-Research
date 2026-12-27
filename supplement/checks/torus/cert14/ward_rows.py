"""Finite Ward relations for the exact projection B rows.
A label for the three blocks of increasing a is the determinant of d^r z^a.
v(t)=t^p prod_{j in Z}(t-z_j), Z the r=2 variables.
"""
from form_rows import *
from collections import defaultdict
from functools import lru_cache
import sys,time
def update(t,r,j,s,a):
    if a<0:return None,0
    u=t[r][j]
    w=sl(t,t[r][:j]+t[r][j+1:],r)
    if a in w[s]:return None,0
    l=sum(x<a for x in w[s])
    v=sl(w,w[s][:l]+(a,)+w[s][l:],s)
    parity=sum(map(len,t[:r]))+j+sum(map(len,w[:s]))+l
    return v,(-1)**parity
@lru_cache(None)
def pw(t,d):
    if d==0:return ((t,sum(map(len,t))),)
    return tuple((b,v)for r,h in enumerate(t)for j,a in enumerate(h)
                 for b,v in [update(t,r,j,r,a+d)]if v)
@lru_cache(None)
def mult(t,d):
    D=defaultdict(int)
    for i in range(d):
        for u,s in pw(t,i):
            for b,v in pw(u,d-1-i):D[b]-=s*v
    if d:
        for b,v in pw(t,d-1):D[b]+=d*v
    return tuple((b,v)for b,v in D.items()if v)
@lru_cache(None)
def piece(t,d):
    D=defaultdict(int)
    for r,h in enumerate(t[:2]):
        for j,a in enumerate(h):
            b,v=update(t,r,j,r+1,a+d)
            if v:D[b]+=v
            b,v=update(t,r,j,r,a+d-1)
            if v:D[b]-=v*(a+d)
    for b,v in mult(t,d):D[b]+=v
    return tuple((b,v)for b,v in D.items()if v)
def wardraw(t,p):
    D=defaultdict(int)
    c=len(t[2])
    for z,h in strips(t[2]):
        for a,v in piece(sl(t,z,2),c+p-h):
            D[a]+=(-1)**h*v
    return D
def rows(n,e):
    ids=idmap(n,e)
    for f in range(e+2):
        for t in labels(n,f):
            p=e-f-len(t[2])+1
            if p<0:continue
            yield (t,p),{ids[a]:v for a,v in wardraw(t,p).items()if v}
def elim(M,p=65521):
    W={}
    for r in M:
        L={i:v%p for i,v in r.items() if v%p}
        while L:
            i=max(L)
            if i not in W:
                scale=-pow(L[i],-1,p)
                W[i]={j:v*scale%p for j,v in L.items()}
                break
            a=L[i]
            for j,v in W[i].items():
                c=(L.get(j,0)+a*v)%p
                if c:L[j]=c
                elif j in L:del L[j]
    return W
def main(n,e):
    t=time.perf_counter()
    R=list(rows(n,e));l=len(labels(n,e))
    print(n,e,'labels',l,'raw',len(R),'entries',sum(len(x)for k,x in R),flush=True)
    W=elim(x for k,x in R)
    print('rank',len(W),'upper',l-len(W),'dep',len(R)-len(W),'time',time.perf_counter()-t,flush=True)
    if n<=10:
        xi=[bk(i)-bk(i-1)for i in range(1,n+1)]
        if sum(xi)==sk(n)+e:
            v=exact_row(xi)
            print('root',xi,'max',max(map(abs,v)),'ward residual',max(abs(sum(v[j]*c for j,c in x.items())) for k,x in R))
if __name__=='__main__':main(*map(int,sys.argv[1:]))
