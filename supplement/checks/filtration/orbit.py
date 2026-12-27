"""Reduce a constant readout Y from a matrix pencil A+n B at all n simultaneously.
After a column basis change X=A+t B has pivot rows e_i. On their span iterate e_i -> B_i.
A stable orbit gives annihilation except at roots of its characteristic polynomial.
"""
from pencil import *
from flint import fmpq,fmpq_mat,fmpz_poly
def evalturn(e,k,t0=0,limit=None):
    t=monotonic()
    A,B,Y=mats(e,k,limit=limit)
    X=A+t0*B
    g=X.nrows()
    C=fmpz_mat(X.tolist()+B.tolist()+Y.tolist()).transpose()
    print('data',e,k,C.nrows(),C.ncols(),flush=True)
    RR,den,r=C.rref()
    piv=[next(i for i,x in enumerate(l) if x) for l in RR.tolist()[:r]]
    assert all(z<2*g for z in piv)
    a=sum(z<g for z in piv)
    EE=fmpq_mat(RR.tolist()[:r]).transpose()/den
    J=[list(row) for row in EE.tolist()]
    W=fmpq_mat([J[g+i] for i in piv[:a]])
    R=fmpq_mat(J[2*g:])
    print('rowspace X, B',a,r,'max den bits',int(den).bit_length(),'Y rank',R.rank(),'t',round(monotonic()-t,2),flush=True)
    def independent(D):
        T,h=D.transpose().rref()
        return [next(i for i,x in enumerate(l) if x) for l in T.tolist()[:h]]
    def forward(V):
        S=V.tolist()
        assert all(not any(x[a:]) for x in S)
        return fmpq_mat([x[:a] for x in S])*W
    def reduce(Y):
        D,h=Y.rref()
        return fmpq_mat(D.tolist()[:h])
    S=reduce(R)
    j=0
    while True:
        F=forward(S)
        T=reduce(fmpq_mat(S.tolist()+F.tolist()))
        if T.nrows()==S.nrows():break
        S=T;j+=1
    ix=[next(i for i,x in enumerate(row) if x) for row in S.tolist()]
    D=fmpq_mat([[row[b] for b in ix] for row in F.tolist()])
    assert D*S==F
    p=D.charpoly()
    print('orbit',e,k,j,'rank',S.nrows(),'t',round(monotonic()-t,2),flush=True)
    # p(t)=det(t-D); (-v)^m p(-1/v)=det(1+vD)
    u=p.degree()
    cs=[int(p[u-i]*p.denom())*(-1)**i for i in range(u+1)]
    pol=fmpz_poly(cs)
    print('det polynomial in n-',t0,pol.factor(),flush=True)
    suffix='' if limit is None else f'_j{limit}'
    out=Path('cert')/f'orbit_{e}_{k}{suffix}.json'
    data={'e':e,'k':k,'centre':t0,'column_rank':r,'pivot_rows':piv[:a],
          'orbit_dimension':S.nrows(),'determinant':cs,
          'basis':[[str(x) for x in row[:a]] for row in S.tolist()],
          'endomorphism':[[str(x) for x in row] for row in D.tolist()]}
    out.write_text(json.dumps(data,separators=(',',':')),encoding='utf8')
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:evalturn(*args)
    else:
        for e,k in [(10,3),(8,5)]:evalturn(e,k,0)
