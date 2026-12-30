"""Affine identities only. No diagonalization or size fitting."""

def affine_basis(n):
    yield (0,)*n
    for i in range(n):yield tuple(int(i==j) for j in range(n))
def early():
    for m,p,T,B,W,C in affine_basis(6):
        D=4*m-4
        for k,d,t,x,y,z,u,v,q,r in [
            (4,2,17,7,13,6,11,5,m,3),(4,3,17,7,12,6,11,5,m-2,2),
            (4,4,17,7,0,6,11,5,m-4,0),(7,21,29,11,0,10,19,9,m-7,0)]:
            J=B if r else 0
            S=3*m-3*p-k-T-2*J-W-2*C
            assert k*D-2*d-t*p-x*T-y*J-z*W-u*C-v*S==q-2*p-2*T-r*J-W-C
            rhs=D-v-3*p-(T if not r else 0)-2*J-2*C-2*(S-1)
            assert rhs==3*p+(2*T if r else T)+2*J+2*W+2*C-2*m+(3 if k==7 else 1)
        S=3*m-3*p-T-W-2*C
        assert D+4-5*p-3*(T-1)-2*W-3*C-S==m+3-2*p-C-2*T-W
        assert D-3*p-T-2*C-2*(S-1)==3*p+T+2*W+2*C-2*m-2
def late():
    K=[3,4,3,1,2,1]
    t=[-1,4,2,-1,0,0]
    J=[[14,16,11,4,7,3],[16,22,17,6,11,5],[11,17,14,4,9,4],
       [4,6,4,2,3,1],[7,11,9,3,6,3],[3,5,4,1,3,2]]
    for m,p,a,b,w,c in affine_basis(6):
        D=4*m-4;s=3*m-3*p-4*a-3*b-w-2*c
        U=[p,a,b,w,c,s]
        G=[K[i]*D-2*t[i]-sum((U[j]-(i==j))*J[i][j] for j in range(6)) for i in range(6)]
        assert G==[3*m+4-5*p-4*a-2*b-w-c,m-2-p-2*a-2*b-w-c,p-2-a-2*b-c,
                   m-p-2*a-b-w-c,2*p+a-m-2,3*p+3*a+2*b+w+c-2*m-2]
        if not a:assert G[0]+G[3]-s==m+4-3*p-w
    for b,c in affine_basis(2):
        p=2*b+c+2;m=2*p-2;s=3*b+c
        assert 3*p+3*b+2*c+s==3*m
        U=[p,0,b,0,c,s]
        for i in [0,2,4,5]:
            assert K[i]*(4*m-4)-2*t[i]==sum((U[j]-(i==j))*J[i][j] for j in range(6))
if __name__=='__main__':
    assert __debug__
    early();late()
    print("All linear identities and the full saturation family checked on an affine basis.")
