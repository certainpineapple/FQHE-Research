"""Slater expansion of D12,137 on the rows entering the local pulse."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
from form_rows import *
from pulse_coeff import collect, evals, msg,p
from collections import Counter
import sys,time

def paths():
    lo=[0,0,1,3]+[sk(i)for i in range(4,13)]
    def gen(x,s):
        n=len(x); k=12-n
        if not k:
            if s==137:yield x
            return
        a=x[-1]+1 if n else 0
        b=(137-s-comb(k,2))//k
        if n<3:b=min(3,b)
        for z in range(max(a,lo[n+1]-s),b+1):
            yield from gen(x+(z,),s+z)
    return list(gen((),0))
def shiftmap(n,k):
    # Build all elementary shift maps for the n-1 particle rows.
    G=[[]for _ in range(k+1)]
    for h in range(k):
        for i,t in enumerate(labels(n,h)):
            a,b,c=map(strips,t)
            for x,r in a:
                if h+r>k:continue
                for y,s in b:
                    if h+r+s>k:continue
                    for z,v in c:
                        e=h+r+s+v
                        if e>k or e==h:continue
                        G[e].append((h,i,idmap(n,e)[x,y,z]))
    ret=[]
    for e,V in enumerate(G):
        D=defaultdict(list)
        for h,i,j in V:D[h].append((i,j))
        ret.append({})
        for h,z in D.items():
            r,s=np.array(z,np.int32).T
            L=np.flatnonzero(np.r_[True,np.diff(r)!=0])
            assert (np.diff(r)>=0).all()
            assert int(max(np.diff(np.r_[L,len(r)])))*p<2**60
            ret[-1][h]=(r[L],s,L)
    return ret
def powers(n,x,k,F):
    V={k:x}
    for step in range(2):
        U={i:v.copy() for i,v in V.items()}
        for i,A in V.items():
            for h,(r,s,L)in F[i].items():
                if h not in U:U[h]=np.zeros((len(labels(n,h)),x.shape[1]),np.int64)
                # Rectangular smooth-segment additions, shape is (coefficient, prefix).
                for b in range(0,x.shape[1],max(1,1000000//len(s))):
                    a=A[s,b:b+max(1,1000000//len(s))]
                    l=np.add.reduceat(a,L,axis=0)
                    U[h][r,b:b+a.shape[1]]=(U[h][r,b:b+a.shape[1]]+(-1)**(i-h)*l)%p
        V=U
    return V
def remove(n,e):
    G=defaultdict(list)
    for j,t in enumerate(labels(n,e)):
        i=0
        for r,w in enumerate(t):
            for k,a in enumerate(w):
                X=t[:r]+(w[:k]+w[k+1:],)+t[r+1:]
                h=delta(n)+e-(a-r)-delta(n-1)
                G[h,r].append((j,idmap(n-1,h)[X],(-1)**(n-1-i)))
                i+=1
    ret=[]
    for (h,r),v in G.items():
        row,col,sign=np.array(v,np.int64).T
        L=np.flatnonzero(np.r_[True,np.diff(row)!=0])
        ret.append((h,r,row[L],col,sign,L))
    return ret
def image(paths):
    by=[defaultdict(dict) for i in range(13)]
    for x in paths:
        for i in range(13):
            f=sum(x[:i])-sk(i)
            m=by[i][f];m.setdefault(x[:i],len(m))
    V={0:np.ones((1,1),np.int64)}
    for n in range(1,13):
        E=by[n]
        U={e:np.zeros((len(labels(n,e)),len(M)),np.int64)for e,M in E.items()}
        D={e:remove(n,e)for e in E}
        maps=shiftmap(n-1,max(V))
        src=defaultdict(list)
        for e,M in E.items():
            for x,i in M.items():
                h=sum(x[:-1])-sk(n-1)
                src[h,e].append((i,by[n-1][h][x[:-1]]))
        for f,A in V.items():
            W=powers(n-1,A,f,maps)
            for e,Y in U.items():
                if (f,e)not in src:continue
                i,j=np.array(src[f,e]).T
                x=sk(n)+e-sk(n-1)-f
                for h,r,row,col,sign,L in D[e]:
                    if h not in W:continue
                    c=(1,x+1,(x+1)*(x+2))[r]
                    S=W[h][np.ix_(col,j)]*sign[:,None]
                    Y[np.ix_(row,i)]+=c*np.add.reduceat(S,L,axis=0)
        V={e:Y%p for e,Y in U.items()}
        assert 12*26**2*p<2**63
        msg('prefix',n,'excess',max(E),'rows',sum(len(z)for z in E.values()))
    assert list(by[12][0])==paths
    return V[0].T
def pulse():
    P=paths()
    msg('paths',len(P))
    X=image(P);B=np.array(P,dtype=np.int64)
    Z=collect(B,X,137)
    y=list(evals(Z,[3]))[0]
    msg('final',len(B),len(X),int(y[0]))
    assert y[0]==2935
    msg('PULSE PASS')
if __name__=='__main__':pulse()


