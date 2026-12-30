from res_space import *
from copy import copy
def lower(k,j,d,vals):
    # read powers by deleting particles and centers
    l=k+3*j;e=d-deg(k)
    R=[]
    for (a,b),s in vals.items():
        if a>k or b>j or (a,b)==(k,j):continue
        qs=(1,)*(k-a)+(3,)*(j-b)
        def rec(l,e,j,qs):
            if not qs:return fp(l,e,j)
            V=[]
            q=qs[0]
            t=deg(l)+e
            for h in range(t-deg(l-q),-1,-1):
                m=t-h
                if m>=s+4*a*b+6*b*(b-1)+sum(30*q for q in qs[1:]):break
                if not qs[1:] and m>=s+4*a*b+6*b*(b-1):break
                if qs[1:] and m-deg(l-q)>6:break
                W=rec(l-q,m-deg(l-q),j-(q==3),qs[1:])
                if W:V+=(fmpz_mat(W)*(operator(l,e,h) if q==1 else tripleop(l,e,h))).tolist()
            return V
        R+=rec(l,e,j,qs)
    return R
def gated(k,j,d,vals):
    G=copy(leaf(k,j,d-deg(k),True))
    with redirect_stdout(StringIO()):B=lower(k,j,d,vals)
    if B and G.dim:
        T=G.maps[0]
        T=T@ker(arr(nmod_mat(fmpz_mat(B),P))@T%P)%P
        G.maps=[T];G.dim=T.shape[1]
    say('gated',k,j,d,G.dim)
    return G


def singlebound(k,d,v):
    # A sparse subset of rows, already sufficient. Read the largest free powers first.
    l=k+3;e=d-deg(k)
    def sub(l,e,prev):
        if l<=6:return []
        W=[]
        for i in range(min(prev,deg(l)+e-deg(l-1)),-1,-1):
            m=deg(l)+e-i
            a=m-deg(l-1)
            if m-4*(l-4)<v[l-4]:
                M=fp(l-1,a,1)
            elif any(m-4*(l-4)-(l-4-b)*(i-4)<s for b,s in v.items() if b<l-4):
                M=sub(l-1,a,i)
            else:continue
            if M:W+=(fmpz_mat(M)*operator(l,e,i)).tolist()
        return W
    with redirect_stdout(StringIO()):
        R=fp(l,e,2)+rows(l,e,1,'D')+sub(l,e,20)
        size=len(fp(l,e,1))
    say('zero single',k,d,rk(R),size)
    assert rk(R)==size
def warm():
    for k,d in [(5,6),(6,12),(7,19),(7,20)]:
        singlebound(k,d,{3:0,4:2,5:6,6:12})
    singlebound(6,13,{3:0,4:3,5:7})
    def rec(vals,leaves,parents):
        J={}
        def get(k,j,e,g):return J[k,j,e+deg(k)]
        for k,j,d in leaves:
            J[k,j,d]=gated(k,j,d,vals)
        for k,j,d,a,b,w,r,limit in parents:
            H=Parent(k,j,d-deg(k),True,a,b,w,r,get,16,0)
            assert H.dim<=limit
            J[k,j,d]=H
        return J
    Q=rec({(4,1):2,(3,1):0,(5,1):7,(4,2):2,(3,2):0},
        [(4,2,2),(4,2,3),(5,1,7),(5,1,8),(6,1,13)],
        [(5,2,7,5,0,2,2,1),(6,2,12,5,-1,1,1,0)])
    assert Q[4,2,2].dim==0
    rec({(4,1):3,(3,1):0,(5,1):8,(4,2):3},
        [(4,2,3),(5,1,8)],[(5,2,7,4,-1,1,1,0)])
    for k,d in [(6,14),(5,8)]:
        v={(2,1):-1,(3,1):1,(4,1):4,(5,1):8}
        if k==5:v[1,1]=-1
        assert not gated(k,1,d,v).dim
    rec({(4,1):4,(3,1):1,(2,1):-1,(3,2):1},
        [(3,2,2),(3,2,1),(4,1,4),(5,1,9)],
        [(4,2,4,3,0,2,1,0),(5,2,8,4,-1,1,1,0)])
    # 8,1 order 29 cannot occur given q7,1>=21 and q6,1>=14.
    X=Parent(7,1,3,True,7,0,2,0,leaf,14,0)
    B=Parent(8,1,3,True,8,-1,1,0,lambda *args:X,15,0)
    assert B.dim==0
    # 10,1 order 48 cannot occur under the original unconditional bounds.
    C=Parent(10,1,2,True,10,-2,1,0,leaf,8,0)
    assert C.dim==0
if __name__=='__main__':
    assert __debug__
    warm()
