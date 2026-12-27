"""Exact local support and rank calculator for the fully projected 3/7 state.
Pure Python 3.10+, no floating point and no modular rank guesses.
Theorems in support.md specify when the result is the pure-state rank.
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, combinations
from math import comb, gcd
from readout import row


def M(k):
    return k*(k-1)//2


def min_degree(k):
    """Universal bound, including antisymmetry. s_k may be weaker at k<=3."""
    if not k:
        return 0
    return max(M(k), (7*k*k-15*k-6+2*(k%3 != 0))//6)


def labels(k, lo, top, t):
    """Increasing k-tuples in [lo,top] of sum t, in lexicographic order."""
    if k == 0:
        if t == 0:
            yield ()
        return
    small = max(lo, t-(k-1)*top + M(k-1))
    high = min(top-k+1, (t-M(k))//k)
    for a in range(small, high+1):
        for tail in labels(k-1, a+1, top, t-a):
            yield (a,) + tail


def forms(k, t, flux=None, top=None):
    """All distinct-row determinants of the given degree. No rank assumption."""
    goal = t-k*(k-1)
    bound = goal+2*(k-1)      # the other shifts are >= -2
    if top is not None:
        bound = min(bound, top)
    rows = [(d,r) for d in range(-2, bound+1) for r in range(3)
            if d+r >= 0 and (flux is None or d+r <= flux-2*(k-1)+2)]
    def choose(first, size, remaining):
        if not size:
            if not remaining:
                yield ()
            return
        for i in range(first, len(rows)-size+1):
            if sum(d for d,r in rows[i:i+size]) > remaining:
                break
            for tail in choose(i+1, size-1, remaining-rows[i][0]):
                yield (i,)+tail
    return rows, list(choose(0,k,goal))


def primitive_vector(v):
    c = gcd(*v)
    if c > 1:
        return [x//c for x in v]
    return v


def add_integer(piv, vector):
    """Integer echelon basis for a Q-space. Return whether rank increased."""
    v = list(vector)
    for j in range(len(v)):
        p = v[j]
        if not p:
            continue
        if j not in piv:
            piv[j] = primitive_vector(v)
            return True
        b = piv[j]
        q = b[j]
        g = gcd(p,q)
        u,w = q//g,p//g
        v = primitive_vector([u*x-w*y for x,y in zip(v,b)])
    return False


def rank(vectors):
    piv = {}
    for v in vectors:
        add_integer(piv,v)
    return len(piv)


def independent(vectors, dimension):
    """Normalized Q-echelon rows, used for linear quotient maps."""
    piv = {}
    for v in vectors:
        add_integer(piv,v)
        if len(piv)==dimension:
            break
    return [(j,[Fraction(x,b[j]) for x in b]) for j,b in sorted(piv.items())]


def fermion_count(k, width, t):
    """Coefficient of product (1+a*y^i), 0<=i<width."""
    if t < M(k) or t > k*(width-1)-M(k) or width < k:
        return 0
    if k==0:
        return int(t==0)
    # Bounded partitions by the Gaussian polynomial.
    d = min(t-M(k),k*(width-1)-M(k)-t)
    a=[1]+[0]*d
    for j in range(1,min(k,width-k)+1):
        for i in range(j,d+1):
            a[i] += a[i-j]
        q = max(k,width-k)+j
        for i in range(d,q-1,-1):
            a[i] -= a[i-q]
    return a[d]


def five_new(width, m):
    """Coefficient at m=t-10 of y^4 (1+y) [width-5]_y."""
    a=width-4
    return int(4<=m<=a+2)+int(5<=m<=a+3) if a>=2 else 0


def five_oes_missing(width, m):
    """Coefficient in [a]_y ([a+1]_y-y) + y^4 (1+y) [a-1]_y."""
    a=width-4
    if a<1 or m<0:
        return 0
    return (max(0,min(a-1,m)-max(0,m-a)+1)-int(1<=m<=a)+five_new(width,m))


def five_pes_missing(width, m):
    """m=t-10, d=width-5=F-4, valid for d>=5 on W, d>=6 on C."""
    d=width-5
    u=min(d,m,5*d-m)
    if u<0:
        return 0
    return 1+max(0,u-1)+int(u>=4)+int(u>=5)


def six_missing_peak(width,i):
    """Excluded highest weights, i=t-15, see six.md, F>=12."""
    d=width-6
    if i<0 or i>3*d:
        return 0
    return (max(0,i//2-max(0,i-d)+1)-int(1<=i<=d+1)
            +int(4<=i<=d+4)+int(5<=i<=d+5)
            +{4:-1,5:-2,6:-1,7:-2,10:2,11:1}.get(i,0))


def six_missing(width, m):
    """Cumulative count, avoiding loops of length F."""
    d=width-6
    h=min(m,6*d-m)
    if h<0:
        return 0
    return six_missing_sum(d,h)


def six_missing_sum(d,h):
    # The normalization has basis v^p w^q + v^q w^p (p<=q<=d).
    def tri(u):
        return 0 if u<0 else (u+1)*(u+2)//2
    pairs=(tri(h)-2*tri(h-d-1)+tri(h-2*d-2)+min(d,h//2)+1)//2
    return (pairs-min(h,d+1)+max(0,min(d+1,h-3))+max(0,min(d+1,h-4))
            +sum(v for j,v in {4:-1,5:-2,6:-1,7:-2,10:2,11:1}.items() if j<=h))


def block(k,t,mode="disk",width=None,start=0):
    """Return labels and integer coefficient rows (columns span the support).

    disk: unbounded D, oes: project onto [start,start+width),
    pes: C_k(F) with width=F+1. For W use block_rank with mode="cap".
    The fallback for k=0 or 1 is the obvious identity.
    """
    if k < 0 or start < 0 or mode not in ("disk","oes","pes"):
        raise ValueError("invalid block parameters")
    if mode != "oes" and start:
        raise ValueError("only orbital cuts may be shifted")
    if mode != "disk" and (width is None or width < 0):
        raise ValueError("finite width required")
    flux = width-1 if mode=="pes" else None
    if flux is not None and k and flux < 2*(k-1):
        raise ValueError("physical form (4) used here only for effective flux >= 0")
    top = t if mode=="disk" else start+width-1
    labels_here = list(labels(k,start,top,t))
    if not labels_here:
        return [],[]
    if k<=1:
        return labels_here,[[1]]
    if t<min_degree(k):
        return labels_here,[[] for _ in labels_here]
    basis,cols = forms(k,t,flux,top)
    zero = [0]*len(cols)
    def get(xs):
        if any(sum(xs[:j])<min_degree(j) for j in range(1,k)):
            return zero
        return row(xs,cols,basis,physical_flux=flux)
    return labels_here,[get(xs) for xs in labels_here]


def block_rank(k,t,mode="disk",width=None,start=0,fast=True):
    """Local dimensions. fast uses the proved elementary and reflection cases."""
    if mode not in ("disk","cap","oes","pes"):
        raise ValueError("unknown mode")
    if min(k,start)<0 or (mode!="oes" and start):
        raise ValueError("invalid start or k")
    if mode!="disk" and (width is None or width<0):
        raise ValueError("finite width required")
    if mode=="pes" and k and width-1<2*(k-1):
        raise ValueError("negative effective flux")
    if t<min_degree(k):
        return 0
    if not k:
        return int(t==0)
    if mode!="disk":
        if k>width or t>k*(start+width-1)-M(k):
            return 0
        if mode in ("pes","cap") and fast:
            t=min(t,k*(width-1)-t)
            if t<min_degree(k):
                return 0
    if fast:
        width0=t+1 if mode=="disk" else width
        all_count=fermion_count(k,width0,t-k*start)
        if all_count==0:
            return 0
        if k<=3 or (mode=="oes" and k<=start+1):
            return all_count
        if k==4 and start==0:
            if mode=="disk":
                return all_count-int(t>=6)
            if mode=="oes":
                return all_count-int(6<=t<=width+2)
            if mode=="cap" or (mode=="pes" and width>=8):
                return all_count-int(6<=t<=4*(width-1)-6)
        if k==5 and start==0:
            m=t-10
            if mode=="disk":
                return all_count-(1+max(0,m-1)+int(m>=4)+int(m>=5))
            if mode=="oes":
                return all_count-five_oes_missing(width,m)
            if (mode=="cap" and width>=10) or (mode=="pes" and width>=11):
                return all_count-five_pes_missing(width,m)
        if k==6 and mode in ("pes","cap","disk"):
            if mode=="disk" or width>=13:
                return all_count-six_missing(width0,t-15)
    if mode=="cap":
        xs,R=block(k,t)
        return rank(R)-rank(v for a,v in zip(xs,R) if a[-1]>=width)
    return rank(block(k,t,mode,width,start)[1])


def multiplet(k,F,m):
    """Multiplicity of L=kF/2-m in C. m is the relative angular momentum."""
    if m<0 or 2*m>k*F:
        return 0
    return block_rank(k,m,"pes",F+1)-block_rank(k,m-1,"pes",F+1)


def orbital_body(width,start=0,verbose=False):
    """Exact finite-window primitive dimensions. Small widths only."""
    if width<0 or start<0:
        raise ValueError("negative width or start")
    prev={0:({():0},[(0,[Fraction(1)])])}
    ans={}
    for k in range(1,width+1):
        cur={}
        for t in range(k*start+M(k),k*(start+width-1)-M(k)+1):
            xs,A=block(k,t,"oes",width,start)
            piv=independent(zip(*A),len(xs))
            cur[t]=({x:i for i,x in enumerate(xs)},piv)
            if len(piv)==len(xs):
                continue
            # The joint map v -> (c_i v mod S_{k-1})_i.
            # Each column is computed by contracting one Slater configuration.
            def images():
                for x in xs:
                    w=[]
                    for i in range(start,start+width):
                        if t-i not in prev:
                            continue
                        ix,basis=prev[t-i]
                        if len(ix)==len(basis):
                            continue
                        vec=[Fraction(0)]*len(ix)
                        if i in x:
                            p=x.index(i)
                            vec[ix[x[:p]+x[p+1:]]]=Fraction((-1)**p)
                            for j,b in basis:
                                if vec[j]:
                                    vec=[a-vec[j]*d for a,d in zip(vec,b)]
                        w.extend(vec)
                    # Scale whole columns only, preserving the rank.
                    from math import lcm
                    den=lcm(*(z.denominator for z in w))
                    yield [int(z*den) for z in w]
            missing=len(xs)-rank(images())-len(piv)
            if missing<0:
                raise ArithmeticError("support not contraction closed")
            if missing:
                ans[k,t]=missing
        prev=cur
        if verbose:
            print("k",k,"support",sum(len(a) for _,a in cur.values()),
                  "new",sum(v for (j,t),v in ans.items() if j==k),flush=True)
    return max((k for k,t in ans),default=0),ans


def test():
    # Prove degree-generation at F=2,4,7 for k=2,3,4 by the exact same algorithm
    # with physical weights and WITHOUT using closed formulas or reflection.
    for k,F in [(2,2),(3,4),(4,7)]:
        direct=[block_rank(k,t,"pes",F+1,fast=False)
                for t in range(M(k),k*F-M(k)+1)]
        target=[fermion_count(k,F+1,t)-int(k==4)
                for t in range(M(k),k*F-M(k)+1)]
        print("C: k",k,"F",F,"direct",direct,"target",target,flush=True)
        assert direct==target
    for width in range(1,9):
        for k in range(1,min(4,width)+1):
            for t in range(M(k),k*(width-1)-M(k)+1):
                for mode in ("oes","cap"):
                    a=block_rank(k,t,mode,width,fast=False)
                    b=block_rank(k,t,mode,width)
                    assert a==b,(k,t,mode,width,a,b)
        print("verified k<=4, unshifted width",width,flush=True)
    assert block_rank(4,8,"oes",5)==1 and block_rank(4,8,"cap",5)==0
    disk5=[block_rank(5,t,"disk",fast=False) for t in range(16,21)]
    print("k=5, D t=16..20",disk5,flush=True)
    assert disk5==[2,4,8,12,18]
    C5=[block_rank(5,t,"pes",11,fast=False) for t in range(10,26)]
    print("k=5, F=10, C t=10..25",C5,flush=True)
    assert C5==[0,0,0,0,0,0,2,4,8,11,15,17,21,22,24,24]
    for width in range(5,9):
        for t in range(10,5*(width-1)-10+1):
            a=block_rank(5,t,"oes",width,fast=False)
            b=block_rank(5,t,"oes",width)
            assert a==b,(5,t,"oes",width,a,b)
        print("verified k=5, unshifted width",width,flush=True)


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=["disk","oes","cap","pes","body","test"])
    parser.add_argument("-k",type=int)
    parser.add_argument("-t",type=int)
    parser.add_argument("--flux",type=int,help="F for pes or cap")
    parser.add_argument("--ell",type=int,help="number of orbitals for oes or body")
    parser.add_argument("--start",type=int,default=0,help="first retained orbital")
    parser.add_argument("--direct",action="store_true",help="bypass closed formulas")
    args=parser.parse_args()
    if args.mode=="test":
        test()
    elif args.mode=="body":
        if args.ell is None:
            parser.error("--ell required")
        body,new=orbital_body(args.ell,args.start,True)
        print("max body",body,"new at (k,t)",new)
    else:
        if args.k is None or args.t is None:
            parser.error("-k and -t required")
        width=args.flux+1 if args.flux is not None else args.ell
        if args.mode in ("pes","cap") and args.flux is None:
            parser.error("--flux F required")
        if args.mode=="oes" and args.ell is None:
            parser.error("--ell required")
        a=block_rank(args.k,args.t,args.mode,width,args.start,not args.direct)
        print(args.mode,"k",args.k,"t",args.t,"rank",a)
        if args.mode=="pes" and 0<=2*args.t<=args.k*args.flux:
            b=block_rank(args.k,args.t-1,args.mode,width,0,not args.direct)
            print("2L",args.k*args.flux-2*args.t,"multiplicity",a-b)
