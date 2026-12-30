"""Exact inverse-transfer and physical-cap tests. Convention: left, divided derivatives."""
from mix import *
@cache
def opx(k,e,l,typ,s):
    T=labels(k,e)
    U=labels(k-1,l)
    idx={u:i for i,u in enumerate(U)}
    A=fmpz_mat(len(U),len(T))
    for j,t in enumerate(T):
        for u,c in H(t,base(k)+e-base(k-1)-l,typ,2,s).items(): A[idx[u],j]=c
    return A
def tri(k,e,l,typ,s):
    b=base(k)+e-base(k-3)-l
    A=fmpz_mat(len(labels(k-3,l)),len(labels(k,e)))
    for a in range((b+2)//3,e+delta(k)+1):
        i=e+delta(k)-a
        for u in range((b-a+1)//2,min(a,i+delta(k-1),b-a)+1):
            v=b-a-u
            j=i+delta(k-1)-u
            w=1 if a==v else 3 if a==u or u==v else 6
            A+=w*opx(k-2,j,l,typ,s)*opx(k-1,i,j,typ,s)*opx(k,e,i,typ,s)
    return A
def gam(k,e,typ,s=0):
    A=tri(k,e,e,typ,s)
    if e:
        B=fmpz_mat([[4*rise(t,1).get(u,0) for t in labels(k-3,0)] for u in labels(k-3,1)])
        A+=B*tri(k,e,0,typ,s)
    return A
def verify():
    for e in range(2):
        A=joint(9,e,0)
        R=rank(fmpz_mat(cutrows(9,e,0,8)))
        assert A.nrows()==[2,18][e] and R==[2,16][e]
        print('N9',e,A.nrows(),R,flush=True)
    for k,e,j in [(9,0,1),(11,0,2),(11,1,2),(12,0,2),(12,1,2)]:
        A=joint(k,e,j)
        print('full union',k,e,j,rank(A),flush=True)
        assert rank(A)==2*len(labels(k,e))
    for j,typ in enumerate('DJ'):
        for k in [11,12]:
            for e in [0,1]:
                A=cuts(joint(k,e,2))[j]
                assert rank(A)==len(labels(k,e))
                print('triple twice',typ,k,e,rank(A),flush=True)
        assert rank(cuts(joint(9,0,1))[j])==1
        for k in [14,15]:
            for e in [0,1]:
                a=gam(k,e,typ)
                c=a.det()
                assert c
                for s in range(1,6*a.ncols()+1):
                    b=gam(k,e,typ,s)
                    assert b.det()==c
                    if s<=3:assert b==gam(k+3*s,e,typ)
                print('Gamma',typ,k,e,'bound',6*a.ncols(),'constant',c,flush=True)
                single.cache_clear()
                opx.cache_clear()
        vals=[]
        for s in range(17):
            A=opx(12,1,1,typ,s)
            if s<=3:assert A==opx(12+3*s,1,1,typ,0)
            assert abs(int(opx(12,0,0,typ,s)[2,0]))==1
            vals.append(int(sub(A,range(8),range(8)).det()))
        c=[]
        while vals:
            c.append(vals[0])
            vals=[b-a for a,b in zip(vals,vals[1:])]
        print('cap finite differences',typ,c,flush=True)
        assert c[0]>0 and min(c)>=0
if __name__=='__main__':
    assert __debug__
    verify()
