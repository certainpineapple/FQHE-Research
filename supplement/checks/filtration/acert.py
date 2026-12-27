from apoly import *
from flint import fmpq, fmpz, fmpz_poly, fmpq_poly, fmpq_mat
import json
def piv(A,q=65521):
    B,r=matrix(A%q,q).rref()
    return [next(i for i,z in enumerate(row) if z) for row in B.tolist()[:r]]
def select(n=32):
    A=Poly(n).matrix()
    J=piv(A[:,:-1])
    I=piv(A[:,J].T)
    return I,J
def sol(n,I,J):
    A=Poly(n).matrix(I)
    L=matrix(A[:,J]);R=matrix(A[:,-1:])
    U=L.solve(R)
    return [v[0] for v in U.tolist()]
def sample(N=12,lo=20):
    t=monotonic()
    I,J=select()
    D=[]
    for n in range(lo,lo+N):
        X=sol(n,I,J)
        D.append(X)
    print('piv',len(J),'zero',[i for i in range(69) if i not in J],'time',round(monotonic()-t,2),flush=True)
    for i,U in enumerate(D[:4]):
        den=lcm(*[int(t.denominator) for t in U])
        print('n',lo+i,'den',den,'example',U[:4],flush=True)
    return I,J,D
def rat_interp(D,lo,debug=True):
    # solve for a common univariate denominator, at degree up to N-2
    N=len(D);m=len(D[0])
    for total in range(N-1):
        for d in range(total+1):
            p=total-d
            c=[(-1)**i*comb(p+1,i) for i in range(p+2)]
            rows=[[sum(c[z]*D[i+z][k]*(lo+i+z)**j for z in range(p+2)) for j in range(d+1)] for i in range(N-p-1) for k in range(m)]
            W,U=fmpq_mat(rows).numer_denom()
            A=nullrows(W)
            if not len(A):continue
            den=fmpz_poly(A[0].tolist())
            if any(not den(x) for x in range(lo,lo+N)):continue
            if debug:print('den',den,'num degree',p,'d',d,flush=True)
            powers=fmpz_mat([[x**j for j in range(p+1)] for x in range(lo,lo+p+1)])
            B=fmpq_mat([[t*den(lo+i) for t in row] for i,row in enumerate(D[:p+1])])
            Y=fmpq_mat(powers).solve(B).transpose()
            Y0,b=Y.numer_denom()
            return den*b,[fmpz_poly(x) for x in Y0.tolist()]
def interpolate(D,lo):
    N=len(D)
    H=fmpq_mat([[x**j for j in range(N)] for x in range(lo,lo+N)])
    A=H.solve(fmpq_mat(D)).transpose().tolist()
    M=fmpq_poly([1])
    for x in range(lo,lo+N):M*=fmpq_poly([-x,1])
    answers=[]
    for C in A:
        a,b=M,fmpq_poly(C)
        s,t=fmpq_poly(),fmpq_poly([1])
        cand=[]
        while b:
            cand.append((b.degree()+t.degree(),b,t))
            q,r=divmod(a,b)
            a,b,s,t=b,r,t,s-q*t
        if not cand:
            answers.append((fmpq_poly(),fmpq_poly([1])))
        else:
            _,z,t0=min(cand,key=lambda v:v[0])
            answers.append((z/t0[t0.degree()],t0/t0[t0.degree()]))
    B=fmpq_poly([1])
    for z,t in answers:B=B*(t//t.gcd(B))
    Z=[z*(B//t) for z,t in answers]
    d=lcm(*[int(y.denom()) for y in [B]+Z])
    def whole(A):return fmpz_poly([int(x*d) for x in A.coeffs()])
    Q=whole(B)
    V=[whole(y) for y in Z]
    print('degrees',Q.degree(),max(x.degree() for x in V),'factors',Q.factor(),flush=True)
    return Q,V
def output(N=56,lo=21):
    I,J,D=sample(N,lo)
    den,Y=interpolate(D,lo)
    def co(A):return [int(x) for x in A.coeffs()]
    data={'I':I,'J':J,'den':co(den),'Y':[co(t) for t in Y]}
    Path('cert/angle.json').write_text(json.dumps(data,indent=1),encoding='utf8')
def verify(path='cert/angle2.json'):
    data=json.loads(Path(path).read_text())
    J=data['J']
    D=fmpz_poly(data['den'])
    Y=[fmpz_poly(v) for v in data['Y']]
    assert len(Y)==len(set(J))==len(J) and all(0<=v<69 for v in J)
    assert D.degree()==24 and max(y.degree() for y in Y)==41
    shifted=[sum(v*comb(i,r)*12**(i-r) for i,v in enumerate(data['den']) if r<=i) for r in range(D.degree()+1)]
    assert all(v>0 for v in shifted)
    assert len(labels())==561
    assert all(j+sum(h//2 for h in H)<=7 for H,j in tabs(4))
    assert all(j<=6 and max(H)<=7 for H,j in fullnames()[69:])
    print('positive denominator on n>=12; coefficients',len(shifted),flush=True)
    t0=monotonic()
    print('degrees',D.degree(),max(y.degree() for y in Y),'den',D.factor(),flush=True)
    bound=max(D.degree()+42,max(y.degree() for y in Y)+24)
    for n in range(12,13+bound):
        A=Poly(n).matrix()
        p=A[:,J]@np.array([int(y(n)) for y in Y],object)-A[:,-1]*int(D(n))
        assert not np.any(p),(n,np.flatnonzero(p)[:8])
        if n%12==0:print('through',n,'time',round(monotonic()-t0,2),flush=True)
    print('OK, degree bound',bound,'rows',len(labels()),flush=True)
if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='verify':verify()
    else:output(*map(int,sys.argv[1:]))
