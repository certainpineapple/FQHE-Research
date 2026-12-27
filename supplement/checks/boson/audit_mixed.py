"""Independent comparisons for the confluent inputs in the 48 proof.

Use actual right-ordered determinants as child polynomials. Compare recovering
a child by its own residues with computing the parent's sum from the full
determinant expressions. No sampled child nullspace is used.
"""
from hermite_cert import P,s,cut,realspace,Residues,points,labels
from coupled import Family,times_p1
from audit_hermite import evals
from independent import terms,lincomb,left_one

def family(case):
    k,j,d,a,b,wx,wy=case
    H=Family.__new__(Family)
    H.k=k
    H.j=j
    H.case=case
    H.t=s(k+3*j)+d-s(k)
    A=a+4*j
    B=b+4*(k+3*j-3)
    H.ex=A-wx
    H.ey=B-wy
    H.c=k*wx+j*wy-k*A-j*B+2*H.t-1
    H.sign=(-1)**(k*A+j*B+H.t+k*wx+j*wy-1)
    H.kids=[]
    return H

def child(case):
    H=family(case)
    k,j,d,a,b,wx,wy=case
    assert wy==0
    e=d-s(k)
    T=realspace(k,j,d,a,b)
    assert T.ncols()
    m=a+4*j-wx+1
    v=H.t-m-s(k+3*j-1)
    Q=cut(k+3*j,e,1,v)*T
    H.width=T.ncols()
    H.ordinary=[Residues(k,j,d,a,b,m,v,Q,1,wx,wy)]
    for i in (51,79):
        X,Y=points(k,j,i)
        rows=H.rows(tuple(X),tuple(Y),1)
        assert not any(any(r) for r in rows[:-1])
        values=evals(X,Y,labels(k+3*j,e))
        direct=[sum(int(t)*v for t,v in zip(row,values))%P for row in T.transpose().tolist()]
        assert direct==[H.sign*u%P for u in rows[-1]]
        assert direct==H.value(tuple(X),tuple(Y))
    print('child',case,'constraints per point',H.c,'actual columns',T.ncols(),flush=True)
    return H,T

def verify_parent(H,T,case,q,a):
    parent=family(case)
    k,j,d,ax,ay,wx,wy=case
    m=(parent.ex if q==1 else parent.ey)+1
    l=k+3*j-q
    v=parent.t-m-s(l)
    assert H.t==s(l)+v-a
    full=times_p1(l,v-1)*T if a else T
    R=Residues(k,j,d,ax,ay,m,v,full,q,wx,wy)
    for i in (124,201):
        X,Y=points(k,j,i)
        # A direct evaluation of the parent's ordinary input includes
        # explicit derivatives and uses the full weighted p1, not its mean.
        direct=R.values(X,Y,lead=2)
        nested=parent.child(tuple(X),tuple(Y),parent.c+2,q,a,m,H)
        assert any(any(row) for row in direct)
        assert direct==[[(l**a)*t%P for t in row] for row in nested]
    print('parent',case,'q',q,'mean power',a,'passed',flush=True)

def main():
    n=0
    for l in (4,5,6):
        for e in (0,1):
            R=times_p1(l,e).transpose().tolist()
            for g,v in zip(terms(l,e),R,strict=True):
                assert lincomb(l,e+1,v)=={p:x for p,x in left_one(g).items() if x}
                n+=1
    print('p1 coefficient tests',n,flush=True)
    L,T=child((7,1,21,7,0,2,0))
    verify_parent(L,T,(8,1,30,9,0,2,0),1,1)
    verify_parent(L,T,(7,2,21,7,0,1,1),3,0)
    K,R=child((7,1,22,8,1,2,0))
    verify_parent(K,R,(8,1,30,9,0,2,0),1,0)
    print('All mixed-input checks passed.')

if __name__=='__main__':
    main()
