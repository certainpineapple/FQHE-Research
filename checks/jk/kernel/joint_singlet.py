"""A joint Ward identity for three-layer closed-shell singlets."""
from mix import *
def both(A,B):
    return stack(join(A,fmpz_mat(A.nrows(),B.ncols())),join(fmpz_mat(B.nrows(),A.ncols()),B))
def t(l,e,u):
    return both(*[trip(l,e,u,k) for k in 'DJ'])
def vec(l,e,p,raise8):
    cols=labels(l,e)
    wr={c:i for i,c in enumerate(labels(l,e+1))}
    A=fmpz_mat(len(wr),len(cols))
    for i,C in enumerate(cols):
        for b,(h,r) in enumerate(C):
            for a,c in ([(r,h+l-1-r-8),(r-1,p*(l-1)+1-r)] if raise8 else [(r,1)]):
                if not c or a<0:continue
                w=C[:b]+((h+1,a),)+C[b+1:]
                if len(set(w))==l:A[wr[tuple(sorted(w))],i]+=c*sgn(w)
    return A
def block(l,e,raise8):
    return both(*[vec(l,e,p,raise8) for p in (2,1)])
def diff(v):return [v[0]]+diff([b-a for a,b in zip(v,v[1:])]) if len(v)>1 else [v[0]]
def verify():
    U=t(12,1,0)
    H=t(12,1,1)
    Q=joint(9,2,0)
    V=Q*(t(12,1,2)+4*block(9,1,False)*H)
    W=Q*block(9,1,True)*H
    print('dims and ranks U,H,V,W',[(A.nrows(),A.ncols(),rank(A)) for A in [U,H,V,W]])
    assert H.det()
    L=stack(U,V-W)
    I=pivots(L.transpose())
    J=pivots(L)
    size=len(I)
    print('joint pivots',I,J)
    A=sub(stack(U,-W),I,J)
    B=sub(stack(0*U,V),I,J)
    d=diff([int((A+x*B).det()) for x in range(size+1)])
    print('degree coeff sign',[1 if x>0 else -1 if x<0 else 0 for x in d])
    from math import gcd
    print('primitive Newton coefficients',[x//gcd(*d) for x in d])
    for k in range(20):
        if k and d[0] and all(x*d[0]>=0 for x in d):
            print('same sign from s =',k)
            break
        if k:assert d[0]
        d=[x+y for x,y in zip(d,d[1:])]+[d[-1]]
    else:assert False
    assert size==16
if __name__=='__main__':verify()
