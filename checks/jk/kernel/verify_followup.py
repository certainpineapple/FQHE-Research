"""Auxiliary routines for jk10.py. Single-threaded, no precomputed inputs."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
from ward_full import *
from selector import Core,grids,rs
import flint
flint.ctx.threads=1

def verify_jets():
    # Direct check of the JK raising action by polynomial interpolation in t.
    # Weight 24 per root clears denominators in these examples.
    for k,j,e in [(3,2,3),(7,1,2),(9,0,4)]:
        l=k+3*j
        H=leaf(k,j,e,False)
        Z=points(k,j,43)
        for a in range(3):
            U=fullpoints(points(k,j,41+a),k)
            assert np.array_equal(fastrow(l,e,U),np.array(row(l,e,roots2coeff(U))))
        u=fullpoints(Z,k)
        t0=H.t
        d=24*l-2*t0
        M=[]
        t=0
        ts=[]
        while len(M)<=d:
            t+=1
            if not all((1-x*t)%P for x in u):continue
            ts.append(t)
            A=tuple(x*inv(1-x*t)%P for x in u)
            N=prod(pow(1-x*t,24,P) for x in u)%P
            M.append((fastrow(l,e,A)@H.maps[0]%P*N%P).tolist())
        V=nmod_mat([[pow(t,b,P) for b in range(d+1)] for t in ts],P).inv()
        Q=arr(V*nmod_mat(M,P))
        s=sprod([(-x,24) for x in u],3)
        T=H.value(Z,3)
        for b in range(3):
            assert not ((sum(s[b-a]*T[a] for a in range(b+1))-Q[b])%P).any()
    say('independent determinant and raising checks OK')
def low():
    # Low-degree comparisons from report.md, used only after a proper-subset certificate.
    for k,j,b in [(6,0,14),(7,0,21),(8,0,30),(9,0,40),(6,1,12),(7,1,19),
                  (8,1,28),(9,1,38),(7,2,19),(8,2,27)]:
        for d in range(deg(k),b):assert test(k,j,d)
    for k,b in [(2,0),(3,1),(4,4),(5,8),(6,13),(7,20)]:
        for d in range(deg(k),b):assert test(k,2,d,k==7,gamma=-1)
    assert test(8,1,28,alpha=8,pair=15,hw=True)
    assert test(9,1,38,alpha=9,hw=True)
    # Needed without the ten-body selector. No D11[1] assumption here.
    assert Parent(5,2,1,False,5,-2,2,0,leaf,12,0).dim==0
    say('low ranks OK')
if __name__=='__main__':
    assert __debug__
    say(sys.version.split()[0],np.__version__,flint.__version__)
    verify_jets()
    F=shell()
    # The ten-variable extension used later is the SAME cached system.
    assert top9().dim==29
    rs.points=grids
    R=Core(9);R.kernel()
    say('largest external excesses outside shell()',R.need)
    assert all(e<={7:2,8:3,9:5}[l] for l,e in R.need.items())
    low()
    say('all followup checks OK')
