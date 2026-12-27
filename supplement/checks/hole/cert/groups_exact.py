"""Enumeration after the analytic bound on the number of groups. No floating point."""
from itertools import combinations_with_replacement
from collections import Counter
sizes=(4,3,2,2,1,1,2,1)
orders=(4,1,-2,-1,-2,-1,0,0)
J=(4,4,2,3,2,1,0,0)
low=(0,-2,-2,1,4,9,15,22,30)
def touch(i,l):
    if l<i:return touch(l,i)
    if i>=6:return 6 if l==6 else 2
    k=sizes[i]+sizes[l]
    q=low[k]
    if i>=1 and k==4:q=5
    if i>=2 and k==3:q=2
    if i>=4 and k==2:q=0
    return q-orders[i]-orders[l]
T=[[touch(i,l)for l in range(8)]for i in range(8)]
def column(p,d):
    return [low[p+b]-d-r for b,r in zip(sizes,orders)] if p else [0]*8
def all_rows():
    for i in range(8):
        print(T[i],[3*a-4*sizes[i]*b for a,b in zip(T[i],sizes)],3*(J[i]+T[i][i]-2*orders[i])-11*sizes[i])
    for p,d in [(2,-2),(2,-1),(3,1)]:
        print('pre',p,d,[3*a-4*p*b for a,b in zip(column(p,d),sizes)])
def candidates(pre=(0,0,0),limits=J):
    p,d,r=pre
    W=column(p,d)
    groups=8 if p==3 else 6
    out=[]
    for k in range(1,6 if p==3 else 12):
        for v in combinations_with_replacement(range(groups),k):
            M=p+sum(sizes[i]for i in v)
            if M<8 or (M+1)%3 or (p==3 and M!=8):continue
            D=4*((M+1)//3)-5
            z=sum(W[i]for i in v)+2*d-p*D
            if z>r:continue
            s=tuple(sum(T[i][l]for l in v)+W[i]-T[i][i]+2*orders[i]-sizes[i]*D for i in v)
            if all(a<=limits[i]for a,i in zip(s,v)):out.append((M,z,v,s))
    return out
def main():
    all_rows()
    a=candidates((2,-2,2))
    b=candidates((2,-1,3))
    c=candidates(limits=(2,1,*J[2:]))
    d=candidates((3,1,1))
    print('negative two',a,'negative one',b,'regular pair',c,'triplet first',d,sep='\n')
    assert a==[(8,2,(1,1),(4,4))]
    assert b==[(8,2,(0,3),(4,2)),(8,2,(1,1),(3,3)),(11,3,(1,1,1),(4,4,4))]
    assert c==[(8,0,(0,0),(2,2))]
    assert not d
if __name__=='__main__':main()
