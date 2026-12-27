"""Exclude the first three joint orders if every center pole is simple.
Use at most 55 upper-bound columns, all arithmetic modulo 65521.
"""
from local9_certificate import *
def evaluate(t,k):
    f=Path(__file__).resolve().parent/'rank'/('v%d.npz'%t)
    with np.load(f) as data:
        B=data['B']
        ids=np.flatnonzero(B[:,2]==2)
        X=data['X'][ids,:k].copy().astype(np.int64)
        B=B[ids,3:].copy().astype(np.int64)
    print(B.shape,X.shape,flush=True)
    # G(x;0,1,Y) classes. For x exponent tuple with a minimum below 7 the
    # desired pure quadratic has zero output. Use a finite sample of rows.
    markers=[(3,8,15),(4,9,19),(5,10,17),(6,9,16)]
    perm=list(combinations(range(6),3))
    rest=[[z for z in range(6) if z not in t] for t in perm]
    signs=[(-1)**sum(t) for t in perm]
    def rows(g):
        mask=np.logical_and.reduce([np.any(B==u,axis=1) for u in g])
        C=B[mask]
        if not len(C):return np.zeros((80,X.shape[1]),np.int64)
        i,j=np.where(np.logical_or.reduce([C==u for u in g]))
        assert len(i)==3*len(C)
        W=(-1)**j.reshape(-1,3).sum(axis=1)
        C=C[np.logical_and.reduce([C!=u for u in g])].reshape(-1,6)
        X1=X[mask]
        A=np.zeros((90,len(C)),np.int64)
        for t,r,sg in zip(perm,rest,signs):
            a,b,c=C[:,t].T
            d,e,f=C[:,r].T
            K=(c-b)*(b-a)*(c-a)*(f-e)*(f-d)*(e-d)*W*sg
            A[a+b+c-3,np.arange(len(C))]+=K
        return (A%P)@X1%P
    trial=[]
    rank=0
    for h in range(100):
        if h<len(markers):g=markers[h]
        else:
            g=(3+h%4,7+h%8,15+h%13)
        if g[0]>=6:continue
        Z=rows(g)
        trial.extend(Z[np.any(Z,axis=1)])
        r=len(pivots(np.array(trial)))
        if r>rank:
            print('all entries vanish for free x tuple',g,'rank',r,flush=True)
            rank=r
        if rank==k: break
    if t<=139:assert rank==k
    if rank<k:
        Q=null(np.array(trial));print('check additional',Q.shape,flush=True)
        for g in combinations(range(3,28),3):
            if g[0]>=6 or not Q.shape[1]:break
            W=rows(g)@Q%P
            if W.any():
                Q=Q@null(W)%P
                print(g,'remaining',Q.shape,flush=True)
        print('survivors',Q.shape,flush=True)
if __name__=='__main__':
    for t,k in ((137,1),(138,8),(139,18),(140,55)):evaluate(t,k)
