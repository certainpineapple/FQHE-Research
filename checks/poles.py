"""Static TK elimination, sphere polar blocks and exact infinite-radius limit.
Energies in the square brackets of Eq. (32), arXiv:1702.00706.
Pure Python + SymPy. No fitting, no CF states in the three-particle matrices.
"""
import itertools as it
from functools import lru_cache
import sympy as sp
from sympy import Rational as R, sqrt, Matrix, factorial as fac
# Each one-body orbital is (LL, r).  Near the north pole m_z=N_phi/2+LL-r.
def q(o):return o[1]-o[0]
def config(a):return sum(map(q,a))
orbit=[(l,r) for l in (0,1) for r in range(8)]
def configs(k,d):return [a for a in it.combinations(orbit,k)if config(a)==d]
def pair(l,r,j,t):return ((l,r),(j,t))
def raise_index(state,N_phi):
    # One step of total L_- in normalized Slaters, using N_phi^{-1/2} L_- on the disk.
    ans={}
    for p,z in state.items():
        for idx,(l,r) in enumerate(p):
            w=sqrt(r+1) if N_phi is None else sqrt((r+1)*(N_phi+2*l-r))
            a=list(p);a[idx]=(l,r+1)
            if a[0]==a[1]:continue
            assert a[0]<a[1]
            a=tuple(a);ans[a]=ans.get(a,0)+z*w
    return ans
def normal(v):
    z=sp.simplify(sum(w*w for w in v.values()))
    return {i:sp.simplify(w/sqrt(z))for i,w in v.items()}
def hw(N_phi):
    c1={pair(0,0,1,0):sp.Integer(1)}
    c2={pair(0,0,0,1):sp.Integer(1)}
    c4={pair(1,0,1,1):sp.Integer(1)}
    if N_phi is None:
        c3={pair(0,0,1,1):1/sqrt(2),pair(0,1,1,0):-1/sqrt(2)}
        c5={pair(0,0,1,2):R(1,2),pair(0,1,1,1):-1/sqrt(2),pair(0,2,1,0):R(1,2)}
        c6={pair(1,0,1,3):R(1,2),pair(1,1,1,2):-sqrt(3)/2}
        a,b,c=-sqrt(2)/3,R(2,3),sqrt(3)/3
        K=Matrix([[1,1],[1,R(3,2)]])
        mu=R(9,2);e3=sp.Integer(1)
    else:
        s=R(N_phi,2)
        c3={pair(0,0,1,1):sqrt(s/(1+2*s)),pair(0,1,1,0):-sqrt((1+s)/(1+2*s))}
        c5={pair(0,0,1,2):sqrt((2*s-1)/(2*(1+4*s))),
            pair(0,1,1,1):-sqrt((4*s*s-1)/(2*s*(1+4*s))),
            pair(0,2,1,0):sqrt((1+2*s)*(1+s)/(2*s*(1+4*s)))}
        c6={pair(1,0,1,3):sqrt((1+s)/(1+4*s)),pair(1,1,1,2):-sqrt(3*s/(1+4*s))}
        a,b,c=[z/((s+1)*sqrt(6*s-1))for z in (-sqrt(s*(2*s+1)*(4*s+1)/6),sqrt((2*s+1)*(2*s-1)*(2*s+3)/3),sqrt(s/2)*(2*s+3))]
        k=2*(2*s+3)/((4*s+1)*(4*s+3))
        A=(s*s+4*s+1)/(s+1)
        off=sqrt(17*s*s+6*s+1-A*A)
        K=k*Matrix([[5*s+2-A,off],[off,5*s+2+A]])
        mu=6*(2*s+1)*(6*s-1)/(16*s*s-1)
        e3=2*(2*s+3)/(4*s+1)
    u={i:sp.simplify(z*y)for v,z in [(c2,a),(c5,b),(c6,c)] for i,y in v.items()}
    assert sp.simplify(sum(z*z for z in u.values()))==1
    return [(-1,[c1,c4],K),(0,[c3],Matrix([[e3]])),(1,[u],Matrix([[mu]]))],sp.simplify(a*a),mu
def local(N_phi=None):
    groups,w,mu=hw(N_phi)
    tri=configs(3,3)
    assert len(tri)==19 and tri[0]==((0,0),(0,1),(0,2))
    # Fix the spectator.  The remaining pair has deficit t <= 4.
    H=sp.zeros(len(tri))
    for t0,states,C in groups:
        for t in range(t0,5):
            if t>t0:states=[normal(raise_index(v,N_phi))for v in states]
            for o in orbit:
                if q(o)!=3-t:continue
                U=sp.zeros(len(tri),len(states))
                for i,z in enumerate(tri):
                    if o not in z:continue
                    ij=tuple(k for k in z if k!=o)
                    for k,st in enumerate(states):
                        U[i,k]=(-1)**z.index(o)*st.get(ij,0)
                H+=U*C*U.T
    H=H.applyfunc(sp.simplify)
    return H,w,mu
def run(N_phi=None,verbose=False):
    H,w,mu=local(N_phi)
    # The LLL at total deficit 3 is one dimensional (first basis vector).
    # Rationalize the square roots of orbital factorials for exact elimination.
    def scale(o):
        l,r=o
        if N_phi is None:return sqrt(fac(r))
        return sqrt(fac(r)*fac(N_phi+2*l-r)/fac(N_phi+2*l))
    M=sp.diag(*[sp.prod(scale(o) for o in a)for a in configs(3,3)])
    H0=(M.inv()*H*M).applyfunc(sp.simplify)
    if verbose:print('plane' if N_phi is None else N_phi,'H00',H[0,0],'det',H0.det(method='domain-ge'),flush=True)
    U=sp.eye(19)
    f=sp.simplify(H0.inv(method='DM')[0,0])
    g=sp.simplify((H0+mu*U).inv(method='DM')[0,0])
    e0=sp.simplify(1/f)
    e1=sp.simplify(1/((1-w)*f+w*g))
    d=sp.simplify(e1-e0)
    out=[f,g,w,mu,e0,e1,d]
    if verbose:print('f,g,w,mu,Ea0,Ea1,delta',out)
    print('flat' if N_phi is None else N_phi,*[round(float(z),12)for z in out],flush=True)
    assert 0<g<f and 0<w<1 and d>0
    return out
if __name__=='__main__':
    run(verbose=True)
    import sys
    for arg in sys.argv[1:]:run(int(arg))
