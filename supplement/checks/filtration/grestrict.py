from tied import *
from opgen import gen_ext
def restrict_G(n,e=6,q=251,verbose=True):
    X,ix=cone(n,e,0)
    G=globalrows(n,e,q);R=readrow(n,e,q)
    W=np.vstack([G,R]).T
    lo=np.array([j<=1 for H,j in X])
    small=np.array([j==2 and 1 in H for H,j in X])
    ga=np.zeros((len(X),2*n),np.int64)
    S=2*n-e-1
    for i,(H,j) in enumerate(X):
        typ=sum(h%2 for h in H)-1
        if typ not in (0,1):continue
        t=tuple(sorted(H,key=lambda h:h%2!=typ))
        a,b,c=[h//2 for h in t]
        for j0 in range(a,b):
            ga[i,n*typ+j0]=sg(t)*(S+typ+2*j0-3*(a+b-1+c))
    ga%=q
    def apply(H,j):
        def uvcoord(h):
            d,b=dec(h)
            return [(2*d,-d-1),(2*d+3,1)] if b else [(2*d,5*n-2-d),(2*d+3,d+1)]
        # U_d=(F+1-d) C_d-D_d, V_(d+1)=(d+1) C_d+D_d.
        def uvcoord(h):
            d,b=dec(h)
            return [(2*d,-1),(2*d+3,1)] if b else [(2*d,5*n-2-d),(2*d+3,d+1)]
        for x in product(*map(uvcoord,H)):
            t=tuple(h for h,v in x)
            if min(t)<0 or max(t)>2*n+1 or len(set(t))<3:continue
            yield ix[tuple(sorted(t)),j],sg(t)*prod(v for h,v in x)
    data=[];Y=[]
    for t in (0,1):
        for i in range(-1,n+1):
            j=S-t-i
            if j<0:continue
            for b in range(int(i<0),2):
                if i==n and not b:continue
                v=np.zeros(len(X),np.int64)
                for (H,r),x in gen_ext(t,b,i,j).items():
                    for col,z in apply(H,r):v[col]+=z*x
                data.append((t,i,b))
                Y.append(v%q)
    Y=np.array(Y)
    blocks=[W[lo],W[small],ga.T@W%q,Y@W%q]
    if verbose:
        for i in range(4):
            B=np.vstack(blocks[:i+1])
            print(i,'n',n,'G rank',rmat(B[:,:-1],q),'full',rmat(B,q),'R rank',rmat(blocks[i][:,-1:],q),flush=True)
        print('rank gen',rmat(Y[:,~lo],q),'both',rmat(np.vstack([ga.T,Y])[:,~(lo|small)],q))
        if n>=12 and (Path('cert')/f'loose_{n}_{e}_4_{q}.npy').exists():
            K=looseK(n,e,4,q)
            print('both with K',rmat(np.vstack([ga.T[:,~lo],Y[:,~lo],K.T]),q),K.shape)
    return X,W,ga,Y,blocks,data
if __name__=='__main__':restrict_G(*map(int,sys.argv[1:]))
