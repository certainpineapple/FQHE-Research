"""Exact inverse-transfer and physical-cap tests.  Convention: left, divided derivatives."""
from columns import *
@cache
def opx(k,e,l,typ,s):
    T=labels(k,e)
    U=labels(k-1,l)
    idx={u:i for i,u in enumerate(U)}
    A=fmpz_mat(len(U),len(T))
    for j,t in enumerate(T):
        for u,c in H(t,base(k)+e-base(k-1)-l,*typ,s).items(): A[idx[u],j]=c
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
    # Old two-family injectivity thresholds fail after adding H.
    for k,e,w in [(7,0,1),(8,1,2),(10,3,3)]:
        A=joint(k,e,0)
        B=rows(joint(k,e,1).tolist()+singlepart(k,e,0,None),A.ncols(),True)
        print("triple-zero HW",k,base(k)+e,A.nrows(),B.nrows(),A.nrows()-B.nrows())
        assert A.nrows()-B.nrows()==w
    for e in range(2):
        A=joint(9,e,0)
        R=rank(fmpz_mat(cutrows(9,e,0,8,None,None,True)))
        assert A.nrows()==[3,27][e] and R==[3,24][e]
        print('N9',e,A.nrows(),R)
    for k,e,j in [(9,0,1),(11,0,2),(11,1,2),(12,0,2),(12,1,2)]:
        A=joint(k,e,j)
        print('joint',k,e,j,rank(A))
        assert rank(A)==3*len(labels(k,e))
    for typ in families:
        if typ==('D',1):
            assert opx(12,1,1,typ,0).rank()==7
            print("H at N=12: first excess power alone has rank 7")
        print('Gamma0 bridge 12-9',typ,gam(12,0,typ).det())
        assert gam(12,0,typ).det()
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
            A=stack(opx(12,1,1,typ,s),opx(12,1,0,typ,s))
            if s<=3:assert A==stack(opx(12+3*s,1,1,typ,0),opx(12+3*s,1,0,typ,0))
            assert abs(int(opx(12,0,0,typ,s)[2,0]))==1
            vals.append(-int(sub(A,[0,1,2,3,4,5,9,12],range(8)).det()))
        c=[]
        while vals:
            c.append(vals[0])
            vals=[b-a for a,b in zip(vals,vals[1:])]
        print('negative joint cap minor, finite differences',typ,c,flush=True)
        assert c[0]>0 and min(c)>=0
if __name__=='__main__':
    assert __debug__
    verify()
    print("PASS joint initial ranks, transfer matrices and both caps")
