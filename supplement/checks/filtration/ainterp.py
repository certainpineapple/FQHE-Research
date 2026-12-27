"""Common denominator interpolation and independent identity check."""
from acert import *
def common(N=86,lo=13,target=42,limit=39):
    I,J,D=sample(N,lo)
    Q=fmpq_mat(D)
    d=len(J)
    M=N-target-1
    T=limit+M
    W=fmpq_mat([[(-1)**v*comb(N-1,v)*(lo+v)**u for v in range(N)] for u in range(T)])
    R=W*Q
    B,c=R.numer_denom()
    X=B.tolist()
    Y=fmpz_mat([[X[i+k][j] for k in range(limit+1)] for i in range(M) for j in range(d)])
    # Determine the first dependent column, which gives a shortest denominator
    A=Y.transpose().tolist()
    # only a few rows are needed to find the candidate
    Y1=fmpz_mat([[X[i+k][j] for k in range(limit+1)] for i in range(M) for j in (0,5,12,28,45,60,65)])
    U,b,r=Y1.rref()
    assert r<limit+1,r
    print('rank',r,flush=True)
    v=prim([-int(U[i,r]) for i in range(r)]+[int(b)])
    den=fmpz_poly(v)
    assert not any(sum(int(a)*int(b) for a,b in zip(row,v)) for row in Y.tolist())
    print('candidate den',den.factor(),flush=True)
    h=target+1
    L=fmpq_mat([[x**j for j in range(h)] for x in range(lo,lo+h)])
    G=fmpq_mat([[t*den(n) for t in q] for n,q in enumerate(D[:h],lo)])
    T,b=(L.solve(G).transpose()).numer_denom()
    den*=b
    Z=[fmpz_poly(y) for y in T.tolist()]
    def co(A):return [int(x) for x in A.coeffs()]
    print('degrees',den.degree(),max(x.degree() for x in Z),'factors',den.factor(),flush=True)
    data={'I':I,'J':J,'den':co(den),'Y':[co(t) for t in Z]}
    Path('cert/angle2.json').write_text(json.dumps(data,indent=1),encoding='utf8')
    verify('cert/angle2.json')
if __name__=='__main__':common(*map(int,sys.argv[1:]))
