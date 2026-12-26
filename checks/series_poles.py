"""Adapted from the local two-hole calculation. Independent row evaluation of the two-point construction and the bilinear readout.
Calculations use exact rational arithmetic, on small matrices only.
"""
import sympy as s
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
from math import prod
from itertools import combinations
from functools import cache
z,h,j=s.symbols("z h j")
def residue_identity(p,r):
    """At a candidate simple pole, test the cancellation before all other derivatives."""
    E=s.symbols('eta:'+str(r))
    T=[-2-i*i for i in range(r)]
    for i,x in enumerate(T):
        # For each pair involving i, test scalar and mixed terms explicitly.
        for k,y in enumerate(T):
            if k==i:continue
            d=x-y
            # nilpotent truncation to powers zero and one in each variable
            Z=1-(E[i]-E[k])/d+(p-1)*E[i]*E[k]/d**2
            q=(z-y+p*E[k])/d
            a=(Z.diff(E[i])*q+Z*q.diff(z)).subs({z:x,E[i]:0}).expand()
            assert a.coeff(E[k],0)==a.coeff(E[k],1)==0
    # Derivative of the Jastrow and the eta derivative of the other multiplication factors
    x,y=s.symbols('x y')
    assert s.cancel(p/(x-y)+s.diff(y-x+p*h,h)/(y-x))==0

def det_hj(A):
    # Entries are at most linear in each nilpotent variable after truncation.
    A0,H,J,HJ=A
    def det(M):return M.det(method='domain-ge')
    if det(A0):
        G=A0.inv()
        return det(A0)*((G*HJ).trace()+(G*H).trace()*(G*J).trace()-(G*H*G*J).trace())
    ans=0
    for i in range(A0.rows):
        M=A0.copy()
        M[i,:]=HJ[i,:]
        ans+=det(M)
        M[i,:]=H[i,:]
        for k in range(A0.rows):
            if k==i:continue
            M[k,:]=J[k,:]
            ans+=det(M)
            M[k,:]=A0[k,:]
    return ans

def read(n,p,t,u):
    N=2*n
    W=list(range(1,n))
    P=p*(N-1)
    beta=s.Rational(p-1,2)
    # Build the actual rows (A,B) in A+B*d/dz of the rational-row construction in B07.
    Q=(z-t+p*h)*(z-u+p*j)
    a=(z-u+p*j)/(t-u)
    b=(z-t+p*h)/(u-t)
    Z=1-(h-j)/(t-u)+(p-1)*h*j/(t-u)**2
    Y=[(z**i,0)for i in range(n-2)]+[(0,z**i)for i in range(n-1)]+[((P+2)*z**(n-2),-z**(n-1))]
    rows=[(Z*(a+h*a.diff(z))/(z-t),Z*h*a/(z-t)),((b+j*b.diff(z))/(z-u),j*b/(z-u))]
    rows += [(A*Q+B*Q.diff(z),B*Q)for A,B in Y]
    # Constant, eta_1, eta_2 and eta_1*eta_2 coordinates.
    coeff=lambda y: [y.subs({h:0,j:0}), y.diff(h).subs({h:0,j:0}), y.diff(j).subs({h:0,j:0}),y.diff(h,j).subs({h:0,j:0})]
    data=[[coeff(A+beta*B.diff(z)),coeff(B),coeff(B.diff(z)),coeff(B.diff(z,2)/2)]for A,B in rows]
    @cache
    def col(a,w,c):
        return s.Matrix([row[c][a].subs(z,w) for row in data])
    def get(x,y):
        return det_hj([s.Matrix.hstack(*[col(a,w,r)for w in W for r in [0,1]],col(a,x,2),col(a,y,2 if x!=y else 3))for a in range(4)])
    d=[prod(x-y for y in W if x!=y)for x in W]
    V=prod(y-x for x,y in combinations(W,2))
    # We may skip the subtraction of a regular Slater here: the BB quotient
    # of any ordinary input is affine in both variables, even before subtraction.
    Y=s.Matrix(len(W),len(W),lambda i,k:s.cancel(get(W[i],W[k])/(d[i]*d[k]*(W[k]-W[i] if i!=k else 1)*V**2)))
    C=s.Matrix(len(W),n-3,lambda i,k:s.Rational(W[i]**k,d[i]))
    R=C.T*Y*C
    goal=s.Matrix(n-3,n-3,lambda i,j:s.Rational(t**i*u**j+u**i*t**j,u-t))
    c=R[0,0]/goal[0,0]
    assert c!=0 and R==c*goal
    # With the monomial rows in Y, only the last boundary column contributes kappa.
    assert abs(c)==P+2-beta*(n-1)
    print('N,p,t,u',N,p,t,u,'exact bilinear readout',R.shape,'common factor',c,flush=True)
    return R
if __name__=='__main__':
    for p in (1,2,3,4):
        for r in range(1,6):residue_identity(p,r)
    print('coefficient-wise simple pole cancellation passed')
    for p in (1,2,3):
        read(4,p,-1,-2)
    for n in (5,6):
        d=n-3
        out=[]
        for a,b in combinations(range(1,d+2),2):
            R=read(n,2,-a,-b)
            out.append([R[i,j] for i in range(d) for j in range(i,d)])
        assert s.Matrix(out).det()!=0
    print('two-point independence and readout passed')
