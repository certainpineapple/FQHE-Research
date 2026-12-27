"""Integer six-particle certificate for the comparison of the CF norm with Phi.
Requires only Python. H_ab is ordered with row-a at the old row-b position.
"""
from itertools import product
from verify_small import coefficient
from math import comb
def det_int(rows):
    a=[list(r)for r in rows]
    n=len(a);prev=1;sign=1
    assert all(len(r)==n for r in a)
    for i in range(n-1):
        j=next((h for h in range(i,n)if a[h][i]),None)
        if j is None:return 0
        if i!=j:a[i],a[j]=a[j],a[i];sign=-sign
        q=a[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                x=q*a[j][k]-a[j][i]*a[i][k]
                assert x%prev==0
                a[j][k]=x//prev
        prev=q
    return sign*a[-1][-1]
def data():
    labels=[(0,3,5,8,10,12),(0,3,6,7,10,12),(0,4,5,7,10,12),
        (1,2,5,8,10,12),(1,2,6,7,10,12),(1,2,6,8,9,12),
        (1,3,4,8,10,12),(1,3,5,7,10,12),(2,3,4,7,10,12)]
    pairs=list(product(range(3),repeat=2))
    def sigma(a,b):
        return [(0,a)]+[(1,c)for c in range(3)if c!=b]+[(2,c)for c in range(3)]
    A=[[(-1)**b*coefficient(sigma(a,b),ax)for a,b in pairs]for ax in labels]
    u=[int(b==a)+a*int(b==a-1)for a,b in pairs]
    v=[(-1)**(b-a)*[1,1,2][b]//[1,1,2][a] if b>=a else 0 for a,b in pairs]
    J=[[int(i==j)+2*u[i]*v[j] for j in range(9)]for i in range(9)]
    print('H_ab')
    for x,row in zip(labels,A):print(x,row)
    print('u v',u,v)
    print('det',det_int(A),'mod 65521',det_int(A)%65521,'det(I+2uv^T)',det_int(J))
    assert det_int(A)!=0 and det_int(J)==7
    return A
if __name__=='__main__':data()

