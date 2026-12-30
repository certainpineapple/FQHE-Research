"""Projected interpolation used by the ten-body test."""
from lift import *
def interpolate_check(k,e,q):
    Z=Random(462).sample(range(300,5000),k-q)
    t=deg(k)+e
    X=nmod_mat([[pow(i,j,P) for j in range(t+1)] for i in range(t+1)],P)
    Y=nmod_mat([row(k,e,roots2coeff(Z+[i]*q)) for i in range(t+1)],P)
    C=X.inv()*Y
    for u in range(3):
        b=t-deg(k-q)-u
        A=operator(k,e,b) if q==1 else tripleop(k,e,b)
        v=row(k-q,u,roots2coeff(Z))
        w=(nmod_mat([v],P)*nmod_mat(A,P)).tolist()[0]
        assert (C.tolist()[b] if b<=t else [0]*len(w))==w,(k,e,q,b)
    print("deletion verified",k,e,q)
