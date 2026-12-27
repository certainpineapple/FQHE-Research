"""Independent spot checks for both jet libraries, not needed by the rank proof.

The DLLs use products of jets in square-zero parameters. This verifier sums
over assignments of slots by hand and differentiates products of univariate
linear factors by their first two logarithmic derivatives instead.
"""
from itertools import permutations,combinations
from functools import lru_cache
import numpy as np
import five as f
import local_bounds as t
from residues import expand,orders,slots
P=65521
@lru_cache(None)
def inv(x):
    return pow(x,-1,P)
def direct(monomials,x,y,l,o):
    coeff=[0]*3
    # Each J_u contributes an ordered list of elementary pole orders.
    for pat in monomials:
        reps=[(i,r) for i,(u,b) in enumerate(pat) for r in ((),(1,),(2,),(1,1))[u]]
        data=(sum(b for _,b in pat[:3]),1,0,0)
        def mul(data,a,b,r):
            d,c,s,t=data
            if not a:
                assert b and isinstance(r,int)
                return d+r,c*pow(b,r,P)%P,s,t
            v=b*inv(a)%P
            return d,c*pow(a,r,P)%P,(s+r*v)%P,(t+r*v*v)%P
        for i,(u,b) in enumerate(pat):
            data=mul(data,x[i],0,b)
            if not u:continue
            for h in range(len(pat)):
                if i==h:continue
                a=(x[i] if i>=3 else 0)-(x[h] if h>=3 else 0)
                c=x[i]-x[h]-a
                data=mul(data,a,c,orders[u])
        for i in range(3):
            for v in x[3:]:
                data=mul(data,1,-x[i]*inv(v),-10*inv(3)%P)
        for choice in permutations(range(len(reps)),l):
            assigned=dict(zip(choice,y[:l]))
            w=data
            for j,(i,r) in enumerate(reps):
                a=(0 if j in assigned else o)-(x[i] if i>=3 else 0)
                b=assigned.get(j,0)-(x[i] if i<3 else 0)
                w=mul(w,a,b,-r)
            d,c,s,t=w
            assert d>=5
            for i,z in enumerate((1,s,(s*s-t)*inv(2))):
                if d+i<=7:coeff[d+i-5]=(coeff[d+i-5]+c*z)%P
    return coeff

def compare(k,u,B,l):
    x=[2,13,23,31,47,79][:k];y=[3,17,41];o=101
    sample=x+y+[v for z in x[3:]+[0] for v in (inv(o-z),inv(o-z)**2%P)]
    assert len(sample)==(14 if k==5 else 17)
    if k==5:
        A,V=expand(u,B,np.eye(len(B),dtype=np.int64));lib=f.lib
    else:
        A=np.array([u]+B,np.int32)
        V=np.eye(len(B),dtype=np.int64);lib=t.lib
    W=np.zeros((3,len(V)),np.int32)
    lib.jet_rows(l,1,np.array([sample],np.int32),len(V),A,W)
    X=W.astype(np.int64)@V%P
    for i,b in enumerate(B):
        Y=direct(set(permutations(zip(u,b))),x,y,l,o)
        assert Y==X[:,i].tolist(),(k,l,u,b,Y,X[:,i])
    return np.count_nonzero(X)
def run():
    counts={}
    for k,j,d,a in [(5,3,7,5),(5,4,8,5),(5,6,9,5),(6,3,14,6)]:
        for u in t.cm(range(4),k):
            if sum(slots[v] for v in u)!=j:continue
            B,_=t.basis(u,d,a)
            if not B:continue
            chosen={}
            for b in B:
                r=sum(sorted(x+orders[v] for x,v in zip(b,u))[:3])
                if r<=7:chosen.setdefault(r,b)
            if not chosen:continue
            for l in (2,3):
                amount=compare(k,u,list(chosen.values()),l)
                m,n=counts.get((k,l),(0,0))
                counts[k,l]=m+len(chosen),n+int(amount)
    assert len(counts)==4 and all(k and s for k,s in counts.values())
    print('Independent checks (k,l): representatives, nonzero Taylor coefficients')
    for a,b in counts.items():print(a,b)
if __name__=='__main__':run()
