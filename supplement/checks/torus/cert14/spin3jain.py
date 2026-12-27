"""T (V3><V3 q3) applied to D_12,137.  See note 78.
Uses the integer row recursion of pulse12.py. Units suppress one common scalar.
"""
import pulse_coeff as pc
import pulse12
from pulse_coeff import p, msg, comb, np, I, split
from itertools import combinations
def q3(a,b,c):
    # s^5 in det[f(1-s),f'(1-s),f(1+2s)] for f(t)=(t^a,t^b,t^c)
    out=0
    for x,y,z in [(a,b,c),(b,c,a),(c,a,b)]:
        out+=(y-x)*sum(comb(z,j)*2**j*comb(x+y-1,5-j)*(-1)**(5-j) for j in range(6))
    return out
def spin_contract(B,X,t):
    Q=np.zeros((32,32,32),np.int64)
    assert 0<=B.min() and B.max()<27
    for abc in combinations(range(27),3):
        Q[abc]=q3(*abc)%p
    for r0 in range(4):
        ids=np.all(B[:,:3]==np.array(I[r0]),axis=1)
        g=B[ids,3:].astype(np.int64)
        x=X[ids].copy().astype(np.int64)
        T=np.concatenate([g[:,j]for i,j,s in split(9)])
        h=T@(32**np.arange(6))
        a,pos,map1=np.unique(h,return_index=True,return_inverse=True)
        v=np.zeros((len(a),x.shape[1]),np.int64)
        for (j,rest,s),k in zip(split(9),map1.reshape(84,-1)):
            scale=Q[tuple(g[:,j].T)]*s
            np.add.at(v,k,scale[:,None]*x)
        assert 84*len(x)*p**2<2**62
        v%=p
        keep=np.any(v,axis=1)
        U=T[pos[keep]]
        W=v[keep]
        d=t-12+r0-U.sum(1)
        msg('spin_contract',r0,len(x),len(a),len(W),d.min(),d.max())
        yield r0,U,W,d
def main():
    assert 2*q3(0,1,5)-5*q3(0,2,4)+20*q3(1,2,3)==9*54
    P=pulse12.paths()
    X=pulse12.image(P)
    B=np.array(P,dtype=np.int64)
    assert X.shape==(15251,1)
    pc.contract=spin_contract
    Z=pc.collect(B,X,137)
    val=int(next(pc.evals(Z,[3]))[0])
    msg('spin3 jain contraction',val)
    assert val==35073
    msg('SPIN3 JAIN PASS')
if __name__=='__main__':
    main()
