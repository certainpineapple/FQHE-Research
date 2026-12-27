from reduced import *
def test(n=15,e=6,q=251,kmax=4):
    X=cone(n,e,0)[0]
    hi=np.array([j>=2 for H,j in X])
    H=np.array([H for H,j in X],np.int64)
    J=np.array([j for H,j in X],np.int64)
    G=globalrows(n,e,q);R=readrow(n,e,q)
    W=np.vstack((G,R)).T
    def prob(w):
        z=matrix(np.ascontiguousarray(w),q)
        r=z.rank()
        b=w[:,:-1]
        return r,r-rmat(b,q)
    def sub(b):return prob(W[b])
    B=(~hi)|((H[:,0]==1)&(J==2))
    print('low',sub(~hi),'including j2 + V0',sub(B),flush=True)
    K=looseK(n,e,kmax,q)
    U,Z=fix(n,e,K,q)
    Q=Z.T@W[hi]%q
    print('gauge',prob(np.vstack((W[B],Q))))
    print('known',prob(np.vstack((W[B],Q,U.T@W[hi]%q))))
    key=np.zeros(len(X),bool)
    key[hi]=np.any(U,axis=1)
    print('support',prob(np.vstack((W[B|key],Q))))
    for a in range(1,8):
        b=H[:,1]<=a
        print('two low',a,prob(np.vstack((W[B|b],Q))))
    sets=sorted(set(tuple(h[:2]) for h,j in zip(H[key],J[key]) if j>2))
    for t in sets:
        ids=(H[:,0]==t[0])&(H[:,1]==t[1])
        Y=np.zeros_like(U)
        Y[ids[hi]]=U[ids[hi]]
        print(name(t),prob(np.vstack((W[B|ids],Q))),prob(np.vstack((W[B],Q,Y.T@W[hi]%q))))
    for j0 in range(2,8):
        Z=[U[J[hi]==j].T@W[hi&(J==j)]%q for j in range(2,j0+1)]
        print('first',j0,prob(np.vstack([W[B],Q,*Z])))
if __name__=='__main__':test(*map(int,sys.argv[1:]))
