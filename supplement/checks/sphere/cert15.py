"""Exact finite-field upper bound for the 15-electron 3/7 problem.
All labels are ordinary increasing powers. Uses the integer disk tables plus
the C++ sparse solver. Run from this directory with assertions enabled.
"""
from functools import lru_cache
from collections import Counter
from itertools import accumulate, combinations_with_replacement
from math import comb
import json, numpy as np
import verify as v
P=v.P
if not __debug__:raise RuntimeError('Assertions are required.')

def null(Z):
    """Column basis for the nullspace, via deterministic elimination."""
    z=Z.astype(np.int64)%P
    a,b=z.shape
    free=set(range(b));piv=[]
    for j in range(b):
        i=len(piv);w=np.flatnonzero(z[i:,j])
        if not w.size:continue
        k=i+w[0]
        z[[i,k]]=z[[k,i]]
        z[i]=z[i]*pow(int(z[i,j]),-1,P)%P
        x=np.flatnonzero(z[i+1:,j])+i+1
        z[x,j:]=(z[x,j:]-z[x,j,None]*z[i,j:])%P
        piv.append(j);free.remove(j)
    h=np.zeros((b,len(free)),np.int64)
    for i,j in enumerate(sorted(free)):h[j,i]=1
    for i,j in reversed(list(enumerate(piv))):h[j]=-z[i]@h%P
    assert not np.any(Z@h%P)
    return h

@lru_cache(None)
def data(k,t):
    root=v.here/'local'/f'disk_{k}_{t}'
    m=np.loadtxt(root.with_suffix('.csv'),delimiter=',',skiprows=1,dtype=np.int64)
    G=m[:,:k].copy(); A=m[:,k:].astype(object)
    assert G.tolist()==[list(a) for a in v.configurations(k,t,t) if
        all(sum(a[:i])>=v.low(i) for i in range(1,k))]
    Y=(A%P).astype('int64')
    info=json.loads(root.with_suffix('.json').read_text('utf8'))
    H=info['right_kernel_as_rows']
    if H:
        H=np.array(H,dtype=object)
        assert not (A@H.T).any()
        assert len(v.piv((H%P).astype('int64')))==len(H)
    ids=v.piv(Y.T)
    assert len(ids)==info['rank_over_Q']==Y.shape[1]-len(H)
    return G,Y[:,ids]

def restrictions():
    # (cluster size, degree, smaller cluster size, largest sum tested)
    for k,t,h,s in [(9,71,6,26),(9,72,6,27),(9,73,6,27),(9,74,6,28),(8,54,6,27),
                    (9,71,3,3),(9,72,3,3),(9,73,3,3),(9,74,3,3)]:
        g,Y=data(k,t);z=Y[g[:,:h].sum(axis=1)<=s]
        assert len(v.piv(z))==Y.shape[1]
        print('injective restriction',k,t,h,s,'rank',Y.shape[1])
    d=Counter(map(sum,combinations_with_replacement(range(7),7)))
    assert d[20]==d[21]==94
    assert data(9,71)[1].shape[1]==data(6,26)[1].shape[1]==1
    print('Sym^7(Sym^6) weight 1,0:',d[20],d[21])

def six27():
    """Degree 27 maps, under sum partial, into the line of degree 26."""
    g,Y=data(6,26)
    B=[m for m in v.configurations(6,27,27) if
       all(sum(m[:i])>=v.low(i) for i in range(1,6))]
    R=list(v.configurations(6,26,26));index={m:i for i,m in enumerate(R)}
    A=np.zeros((len(R),len(B)+1),np.int64)
    for j,m in enumerate(B):
        for i,x in enumerate(m):
            if x and (not i or x>m[i-1]+1):
                A[index[m[:i]+(x-1,)+m[i+1:]],j]=x
    for m,x in zip(g.tolist(),Y): A[index[tuple(m)],-1]=-x[0]
    X=null(A)[:-1]%P
    assert len(B)==37 and len(v.piv(X))==X.shape[1]==7
    return B,X

def middle():
    """Six + three + six, inversion-even and inversion-odd parts.
    Assume T_26=0. Test the only free degree, 27, for extendibility."""
    g,y=data(9,72)
    V=null(y[g[:,:6].sum(axis=1)==26])
    U=y@V%P
    B,X=six27()
    a=U.shape[1];b=X.shape[1]
    assert a==6 and b==7
    ids={tuple(m):i for i,m in enumerate(g.tolist())}
    def block(c):
        out=np.zeros((len(B),a),np.int64)
        for j,q in enumerate(B):
            i=ids.get(tuple(sorted(q+c)))
            if i is not None:
                out[j]=(-1)**sum(u>w for u in q for w in c)*U[i]
        return out
    for parity in (-1,1):
        mats=[]
        for c in v.configurations(3,30,45):
            left=block(c);right=block(tuple(30-x for x in c[::-1]))
            A=left[:,None,:,None]*X[None,:,None,:]
            A=A-parity*right[None,:,:,None]*X[:,None,None,:]
            z=A.reshape(-1,a*b)%P
            if np.any(z):mats.append(z[np.any(z,axis=1)])
        E=np.vstack(mats);sol=null(E)
        print('T27 parity',parity,'shape',E.shape,'rank',a*b-sol.shape[1],flush=True)
        assert sol.shape[1]==int(parity==1)
    C=sol[:,0].reshape(a,b)
    T=U@C%P@X.T%P
    # Normalize the first nonzero entry to make the obstruction reproducible.
    i,j=np.argwhere(T!=0)[0]
    T=T*pow(int(T[i,j]),-1,P)%P
    print('T27 normalized at',tuple(g[i]),B[j])
    return g,B,T

def obstruction():
    # With T26=0, T27 is now determined up to scale. Use the reflected
    # T27 entries to solve every column at 28 and check a reflected pair.
    g,B,T=middle()
    ix={tuple(u):i for i,u in enumerate(g.tolist())}
    iy={u:j for j,u in enumerate(B)}
    h,Y=data(9,73);I=np.flatnonzero(h[:,:6].sum(axis=1)<=27)
    J=I[v.piv(Y[I])]
    assert len(J)==Y.shape[1]==27
    W=Y@v.inverse(Y[J])%P
    idx9={tuple(u):i for i,u in enumerate(h.tolist())}
    def predict(a,b):
        assert sum(a)==73 and sum(b)==28 and a[-1]+b[-1]<30
        y=np.zeros(len(J),np.int64)
        for k,l in enumerate(J):
            x=h[l].tolist();z=x+[30-i for i in b[::-1]]
            if len(set(z))!=15:continue
            sign=(-1)**sum(i>j for i in x for j in z[9:])
            m=sorted(z)
            if sum(m[:6])<27:continue
            assert sum(m[:6])==27
            u=ix.get(tuple(30-i for i in m[6:][::-1]))
            v0=iy.get(tuple(m[:6]))
            if u is not None and v0 is not None:y[k]=sign*T[u,v0]%P
        return int(W[idx9[a]]@y%P)
    p=(0,1,2,5,9,11,14,15,16,18,22,25,28,29,30)
    q=tuple(30-i for i in p[::-1])
    vals=[predict(x[:9],tuple(30-i for i in x[9:][::-1])) for x in (p,q)]
    print('even reflection test at 28:',p,q,vals,flush=True)
    assert vals[0]!=vals[1]

def residual_labels(t,F,h):
    # Symmetric R is multiplied by Delta_9. Both endpoint bounds are
    # necessary at every degree in the derivative chain.
    T=t+36;M=F+8
    lo=[comb(i,2)+max(h[i],t-(9-i)*F+h[9-i]) if 0<i<9 else 0
        for i in range(10)]
    def gen(m,left):
        i=len(m);r=9-i
        if not r:
            if not left:yield m
            return
        a=max(m[-1]+1 if m else 0,lo[i+1]-T+left,left-(r-1)*M+comb(r-1,2))
        b=min(M-r+1,(left-comb(r,2))//r)
        for x in range(a,b+1):yield from gen(m+(x,),left-x)
    return list(gen((),T))

def sparse(rows,n):
    rows=sorted([r for r in rows if r],key=lambda r:(r[-1][0],len(r)))
    ind=np.array([0]+list(accumulate(map(len,rows))),np.int32)
    z=np.array([item for row in rows for item in row],np.int32)
    v.lib.setup(n)
    d=n-v.lib.ranker(len(ind)-1,ind,z[:,0].copy(),z[:,1].copy())
    X=np.zeros((n,d),np.int32)
    v.lib.solve(d,X);v.lib.setup(0)
    # Direct substitution verifies the returned modular kernel basis.
    for j in range(0,d,12):
        A=X[z[:,0],j:j+12].astype('int64')*z[:,1,None]
        assert not np.any(np.add.reduceat(A,ind[:-1],axis=0)%P)
    return X.astype('int64')

def tower(F,h,limit):
    oldB=[];oldK=np.zeros((0,0),np.int64)
    for t in range(39,9*F-38):
        B=residual_labels(t,F,h)
        ret={};d=oldK.shape[1]
        for j,m in enumerate(B):
            for i,x in enumerate(m):
                if x and (not i or x>m[i-1]+1):
                    ret.setdefault(m[:i]+(x-1,)+m[i+1:],[]).append((j+d,x))
        for m,x in zip(oldB,oldK):
            ret.setdefault(m,[])[:0]=[(i,int(x[i])) for i in np.flatnonzero(x)]
        # Solve D*c+oldK*a=0. No pole condition is passed to the next step.
        X=sparse(ret.values(),len(B)+d)[d:]
        a=np.cumsum(np.array(B),axis=1)[:,:3]-[0,1,3]
        bad=np.any(a<limit,axis=1)
        assert not null(X[bad]).shape[1]
        print('residual',F,t,'labels',len(B),'columns',X.shape[1],
              'pole rows',int(sum(bad)),'remaining 0',flush=True)
        oldB=B;oldK=X

def ten():
    # Auxiliary bound for N=18. The first ten-variable form would have
    # symmetric degree 49 and individual degree <=10. Multiply by Delta_10.
    h=[0,0,0,0,3,8,14,21,29,39,49]
    B=[a for a in v.configurations(10,19,94)
       if all(sum(a[:i])>=h[i]+comb(i,2) and
              19*i-sum(a[-i:])>=h[i]+comb(i,2) for i in range(1,10))]
    ret={}
    for j,m in enumerate(B):
        for i,x in enumerate(m):
            if x and (not i or x>m[i-1]+1):
                ret.setdefault(m[:i]+(x-1,)+m[i+1:],[]).append((j,x))
    X=sparse(ret.values(),len(B))
    print('Auxiliary ten-variable degree 49:',X.shape,flush=True)
    assert X.shape==(4577,0)

if __name__=='__main__':
    restrictions()
    obstruction()
    tower(9,[0,0,0,0,2,6,11,18,26],[0,1,3])
    tower(10,[0,0,0,0,2,6,12,18,26],[0,2,6])
    ten()
    print('All finite steps for N=15 and the N=18 order bound passed.')

