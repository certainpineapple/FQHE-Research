"""Combine characteristic-zero contact ranks with projection witnesses."""
from penalty import *
from bridge import Pair,Probe,p,Bridge
def scale(s):
    n=s.n;m=s.m;q=s.q
    K=[]
    for l,A in s.cols.items():
        for v in A:
            hs0={sum(s.orbs[j][0]==0 for j in s.H[i]) for i in np.flatnonzero(v)}
            assert len(hs0)==1
            K.append((m+2)**(m+next(iter(hs0)))*fall(m+2*l,l))
    return np.array([v%q for v in K],np.int64) if q else np.array(K,dtype=object)
def conv(T,s):
    q=s.q
    assert q is not None
    return np.array(T%q,np.int64)*np.array([pow(int(x),-1,q) for x in scale(s)],np.int64)[None,:]%q
def joint(n,L,q=p,count=15):
    s,T=test(n,L,q)
    T=conv(T,s)
    r=matrix(T,q).rank()
    for extra in [Probe(s).samples(6)]:
        assert matrix(np.vstack([extra,T]),q).rank()==r
    A,w=Pair(s).data(count)
    b=Bridge(s)
    R=b.data(w)
    def f(t):
        v=np.array(s.joints)<=t
        u=T[:,v];a=A[:,v]
        r=matrix(u,q).rank()
        b0=matrix(np.vstack([u,a]),q).rank()-r
        Z=nullrows(matrix(u,q),q)
        C=Z@a.T%q
        assert matrix(C,q).rank()==b0
        os=[]
        for j in range(3):
            cols=np.array(b.level,dtype=int)<=j
            os.append(matrix(np.vstack([R[:,cols].T,C]),q).rank()-cols.sum())
        return b0,os
    print('W',b.level,'P # extras', [(l,f(l))for l in sorted({2,3,max(s.joints)})],flush=True)
    return s,T
if __name__=='__main__':
    for n in range(4,9):
        for L in range(max(2,n-4)+1):
            if L+n &1 and L>2:continue
            s,T=joint(n,L)
            np.save('qT_%d_%d.npy'%(n,L),T)
        clear()
