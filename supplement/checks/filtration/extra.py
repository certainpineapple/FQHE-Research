"""Finite-size electronic probes, including fewer pairs than the two-point readout uses."""
from direct import *
from joint import p,Bridge
from pair import Pair
E={(4,0):1,(4,2):1,(5,1):2,(5,2):1,(6,0):3,(6,1):1,(6,2):1,(7,1):1}
def many(s,cases,seed=1337):
    q=s.q
    rng=np.random.default_rng(seed+s.n*100+s.L)
    A=[]
    for b,count in cases:
        k=s.n-b//2
        for i in range(count):
            w=rng.choice(q-s.P-100,k+b,replace=False)+s.P+1
            A.append(direct(s,w[:k],w[k:]))
    return np.stack(A)
def test(n,L,q=p):
    t=monotonic()
    s=Spin(n,L,q)
    T=np.load('qT_%d_%d.npy'%(n,L))
    R=Bridge(s)
    Z=len(R.level)+E.get((n,L),0)
    cases=[(2,len(R.level)+2)]
    if E.get((n,L),0):cases.append((4,E[n,L]+2))
    if (n,L)==(6,0):cases.append((6,3))
    A=many(s,cases)
    a=[]
    for l in range(2,max(s.joints)+1):
        sub=np.array(s.joints)<=l
        U=T[:,sub];V=A[:,sub]
        a.append(matrix(np.vstack([U,V]),q).rank()-matrix(U,q).rank())
    print('n L',n,L,'W',len(R.level),'Z',Z,'r(P)-r(T) at upper layers 2,...',a,'time',round(monotonic()-t,2),flush=True)
    return a
if __name__=='__main__':
    for n,L in sorted(E):test(n,L)
    for n,L in [(7,3),(8,0),(8,2),(8,4)]:test(n,L)
