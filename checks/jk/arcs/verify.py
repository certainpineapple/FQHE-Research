"""Reproduce the finite polynomial certificates in the proof. Run python -B verify.py."""
from minors import *
from hashlib import sha256

H = 2*a*a*b + a*a + 4*a*b - 4*a - 2*b*b - 4*b + 3
F = 2*a*a*b + 6*a*b - 4*a - b*b - 7*b + 4
K = 2*a*a*b + 4*a*b - 3*a - b*b - 5*b + 3
paths = ('line','split','diag','single')
cases = [
 (4,0,'A'),(5,0,'AA C'),(6,0,'AC'),(6,1,'AA C'),
 (7,0,'AA'),(7,0,'AC'),(7,1,'AA CT'),(7,2,'AA C AT'),
 (7,3,'W V C AA A'),(8,0,'AC'),(8,0,'AA'),(8,1,'AA'),
 (9,0,'AAA'),(9,0,'AA'),(9,1,'AA')]

def digest(g):
    return sha256(','.join(str(i) for i in g).encode('ascii')).hexdigest()[:12]

def identities():
    assert probes(3,0)==[(2*H,)]
    assert 2*c*(4-2*a)-2*v22==2*H
    assert compressed(7,0,'AAA',2)==[(zero,-32*c**3,-48*c*c*v22)]
    assert compressed(7,0,'CC',2)==[(zero,zero,one)]
    # UAB, remove (u-w)^3. Null row for the two remaining columns of A^3.
    def read(u,w):
        lead,j,l=residual(7,0,((u,3),(w,2)))
        assert not lead
        return (u-w)*(-2*c*l+3*v22*j)
    r,s=read(1,2),read(2,1)
    assert 2*(s-r)==-384*c*F and 4*r-s==-768*c*K
    # AAB and AABx after removing the indicated cross factors.
    R=residual(6,0,((1,2),(2,2)))
    assert R==(192*c*F,)
    f=dot(R,op(7,0,0))[0]
    g=dot(residual(6,1,((1,2),(2,2))),op(7,0,1))[0]
    assert 2*f==384*c*F and 3*(g+6*f)==192*c*c*(a+3)
    # The leading six-electron quotient read by C_0 A_1, last point 2.
    T=labels(6,0)[0]
    assert det(slots(0,T,3)+slots(1,T,2)+[app(0,T,2)]) == -2*c
    # U B x at degree 12. The C factor is omitted on both rows.
    V=compressed(6,1,'AA',3)+[wt(6,1)]
    assert len(V)==8
    def read_W(w):return -v22*w[0]+c*w[3]
    assert not any(map(read_W,V))
    q=dot(residual(5,0,((1,3),)),op(6,1,0))
    p=tuple(x+3*y for x,y in zip(dot(residual(5,1,((1,3),)),op(6,1,1)),q))
    assert read_W(q)==-32*K and read_W(p)==-8*c*(a+3)
    for path in paths:
        h,f,k,c0,j=pathmat([[H,F,K,c,a+3]],path)[0]
        assert all(z(0)>0 and z(1)>0 and not rootsign(z) for z in [h,f,k,c0,j])
        d=(f.derivative()*h-h.derivative()*f)*(-1 if path=='diag' else 1)
        assert d(0)>0 and d(1)>0 and not rootsign(d)
        poly_det=check(pathmat(V+[q],path))
        assert stat(poly_det)[1:]==(0,0,0)
        print('UBS',path,stat(poly_det),digest(poly_det),'positive factors, strict ratio',flush=True)

def certificate(k,e,t,path):
    limit={(7,2):3,(7,3):4}.get((k,e),2)
    def selected(rev=0,pick=0):
        V=rowsM(k,e,t,limit,rev)
        B=pathmat(V,path)
        if path in ('line','split'):return check(B,pick),len(B[0])
        return raw(B,pick)
    g,n=selected()
    r=len(labels(k,e))-len(labels(k,e-1))
    factors=(0,0)
    if k==7 and e in (2,3):
        if path in ('line','split'):
            factors=(3,3) if e==2 else (14,12)
        else:r=24 if e==2 else 42
    assert n==r
    deg=[g.degree()]
    more=[]
    if path in ('line','split'):
        if (k,e) in ((7,2),(9,1)):more=[(1,1)]
        if (k,e)==(7,3):more=[(0,11)]
    elif path=='single' and (k,e)==(9,1):more=[(1,1)]
    for rev,pick in more:
        z,m=selected(rev,pick)
        assert m==n
        deg.append(z.degree())
        g=g.gcd(z)
    assert stat(g)[1:]==factors+(0,), (k,e,t,path,stat(g))
    return (n,deg,stat(g),digest(g))

def run():
    assert __debug__, 'Run without -O'
    print('flint',flint.__version__,'python',sys.version.split()[0])
    identities()
    for pars in [(2,'J',1,1,3),(2,'D',1,2,3),(3,'J',1,1,12),(3,'D',1,2,12),(3,'D',2,5,14)]:
        nr,nc,nr0,J=evidence(*pars)
        print('Syzygy',pars,'training',nr,nc,nr0,'independent slots',J[0],J[-1],flush=True)
    print('k,d,t,path ; size, minor degrees, (gcd degree, ord0, ord1, sign changes), hash')
    for k,e,t in cases:
        for path in paths:
            print(k,base(k)+e,t,path,certificate(k,e,t,path),flush=True)
    print('PASS')

if __name__=='__main__':run()
