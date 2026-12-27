"""Foundational checks and cutoff tracking for the bosonic 3/4 theorem."""
from jets import gamma, s, image, block, stack, size
from hermite_cert import out, dim, certify

EPS={4:0,5:1,6:2,7:2,8:3,9:4,10:2}

class Checks:
    def __init__(self,K,T,n0):
        self.K=K
        self.eps={k:EPS[k] for k in range(4,K+1)}
        self.eps[K]=T-s(K)
        self.ext={}
        assert self.eps[K]>=EPS[K] and 2*T<=K*(4*n0-4)
        gaps=[]
        for k in range(4,K):
            t=s(k)+self.eps[k]
            u=s(k+1)+self.eps[k+1]+1-t
            gap=(3*n0-k)*u-k*(4*n0-4)+2*t
            assert gap>0 and 3*u-4*k>=0 and 3*n0-k>=2
            gaps.append(gap)
        out('descent',K,T,n0,gaps)

    def need(self,k,j,e,gate=True):
        # Each recorded threshold means *all* lower degrees, with no gaps.
        l=k+3*j
        if l<=self.K:
            assert l>=4 and e<=self.eps[l], (k,j,e,gate,self.eps.get(l))
        else:
            mx=max(self.ext.get((k,j,g),-10000) for g in set([gate,False]))
            assert e<=mx, (k,j,e,gate,mx)

    def lower(self,k,j,u,gate):
        # Assert the degree is >= s_k+u in the projected space.
        assert u>=0
        self.need(k,j,u-1,gate)
        for a in range(u):
            assert dim(k,j,a,gate)==0, (k,j,u,a)

    def inputs(self,case,gate=True):
        k,j,d,ax,ay,wx,wy=case
        assert k*wx+j*wy>k*ax+j*ay-2*d+1
        if wx:
            self.need(k-1,j,d-ax+wx-1-s(k-1),gate and k-1>=3)
        if wy:
            self.need(k,j-1,d-ay+wy-1-s(k),gate)

    def extend(self,k,j,a,c,start,widths,gate=True):
        # Upper powers in T_{k,j}: x <= a+e and y <= c+e.
        self.lower(k-1,j,s(k)-s(k-1)-a,gate and k-1>=3)
        self.lower(k,j-1,-c,gate)
        # Smaller e have negative slack, so no translation-invariant element.
        slack=lambda e:k*(a+e)+j*(c+e)-2*(s(k)+e)
        assert k+j>2 and slack(start-1)<0<=slack(start)
        for e,(wx,wy) in enumerate(widths,start):
            case=(k,j,s(k)+e,a+e,c+e,wx,wy)
            self.inputs(case,gate)
            certify(case,gate=gate)
        self.ext[k,j,gate]=start+len(widths)-1

    def single(self,k,j,d,ax,ay,wx,wy,expected=0):
        case=(k,j,d,ax,ay,wx,wy)
        self.inputs(case)
        return certify(case,expected)

def compare(k,j,e,rows):
    R=image(k,j,e)
    assert rows.rank()==R.nrows()==stack(R,rows).rank(),(k,j,e,rows.rank(),R.nrows())
    return R.nrows()

def caps():
    assert gamma(12,0).det()==1 and image(6,1,0).nrows()==1
    for e in [0,1]:
        for k in [11,12]:
            J=image(k-6,2,e)
            assert J.nrows()==image(k,0,e).nrows()==size(k,e)
            out('injective E2',k,e,J.nrows())
        for k in [14,15,17,18]:
            G=gamma(k,e)
            assert G.nrows()==G.ncols() and G.det()==1
            out('Gamma',k,e,G.nrows(),G.det())
        for k in [9,12,15]:
            R=image(k,0,e)
            U=stack(*(block(k,0,e,1,b) for b in range(e+1)))
            assert stack(R,U).rank()==R.nrows()
            assert (R.nrows(),U.rank())==[(1,1),(9,8)][e]
            out('physical',k,e,R.nrows(),U.rank())
    assert [image(9-3*j,j,1).nrows() for j in range(4)]==[9,9,7,1]

def floor_bounds():
    # U_k(a) <= r for every integer m>=3 iff
    # (3m-k)*(r-a+1)-k*(4m-4)+2a is strictly positive throughout.
    for k,a,r in [(6,13,20),(6,14,21),(5,7,13),(5,8,14),
                  (4,3,8),(3,-1,3),(2,-1,1),(1,-2,-1)]:
        slope=3*(r-a+1)-4*k
        gap=(9-k)*(r-a+1)-k*8+2*a
        assert slope>=0 and gap>0
        out('U',k,a,'<=',r,'gap',gap,'slope',slope)
    for a in (19,20,21):
        assert 7*(a+18-1)<9*(a+9)+2
    # Center-decaying functions without an extra vanishing condition.
    b={(2,2):0,(3,2):1,(4,2):4,(5,2):8}
    for k in range(3,7):
        for j in range(3,k+1):
            m=min(b[k-1,a] for a in range(j-1,min(j,k-1)+1))
            b[k,j]=(k*m+j+k-3)//(k-2)
    assert min(b[6,j] for j in range(3,7))>=13
    out('center recursion',sorted(b.items()))

def fundamental():
    ranks=[image(k,0,0).nrows() for k in range(4,10)]
    assert ranks==[1,2,1,3,3,1]
    assert image(1,2,0).nrows()==1
    out('lowest ranks',ranks)
    floor_bounds()
    caps()
    out('All fundamental checks passed.')

if __name__=='__main__':
    fundamental()
