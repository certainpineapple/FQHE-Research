from res_space import *
def rkM(W):return nmod_mat(W.tolist(),P).rank()
def project(k,j,d,X):
    # anchor L at 0; X has k-3 free, j-1 centers
    H=leaf(k,j,d-deg(k),True)
    M=arr(nmod_mat([[pow(a,b,P) for b in range(H.t+1)] for a in range(H.t+1)],P).inv())
    def read(i):
        return fastrow(H.l,H.e,fullpoints((i,2*i,4*i,)+X[:k-3]+(0,)+X[k-3:],k))@H.maps[0]%P
    return M[11]@np.stack([read(i) for i in range(H.t+1)])%P
def try1(k,d):
    H=leaf(k,2,d-deg(k),True)
    V=[]
    for i in range(6):
        X=points(k-3,0,i)
        V.append(project(k,2,d,X+(1,)))
    a=rkM(np.stack(V))
    M=arr(nmod_mat([[pow(i,b,P) for b in range(H.t-10)] for i in range(H.t-10)],P).inv())
    for r in range(1):
        U=points(k-4,0,r)
        B=M@np.stack([project(k,2,d,(1+i,)+U+(1,)) for i in range(H.t-10)])%P
        say("marked",k,d,H.dim,a,rkM(B[2:3]),rkM(B[2:4]))
        assert (H.dim,a,rkM(B[2:3]),rkM(B[2:4]))==((2,2,1,2) if k==4 else (1,1,1,1))
def LCC():
    N=8
    Z=arr(nmod_mat([[pow(a,b,P) for b in range(N+1)] for a in range(N+1)],P).inv())
    W=np.stack([project(7,1,19,(1,1,1+i,2))*inv(pow(2*(1+i),7,P))%P for i in range(N+1)])
    U=Z[2]@W%P
    say("L,4 free triple-2",U)
    assert U.shape==(1,) and U.any()
if __name__=="__main__":
    assert __debug__
    for k,d in [(4,2),(5,6)]:try1(k,d)
    LCC()

# A second projection of the same line: the two-pair coefficient.
if __name__=="__main__":
    V=project(7,1,19,(1,1,2,2))*inv(pow(2,15,P))%P
    say('L and two pairs',V)
    assert V.shape==(1,) and V.any()
