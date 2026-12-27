"""Direct checks of the cut in jet_order.md, using an interleaved row order.
All ranks over F_65521 are supplementary tests of the analytic proof.
"""
from functools import cache
from itertools import combinations,product
from collections import defaultdict
from random import Random
from math import comb
from mark_check import rank
from readout import bits,P,det_mod

if not __debug__:
    raise SystemExit('Keep assertions enabled.')

def sign(a,b):
    return (-1)**sum((a>>(j+1)).bit_count() for j in bits(b))

def cut(S):
    R=S
    ns=3*R
    edge=2*ns
    def row(j,a):
        return 1<<(3*(j+R-1)+a)
    def j(i):return i//3-R+1
    # An intact filled table around the cut, followed by a noncompact top.
    full=(1<<(3*(2*R+S)))-1
    total=full|row(R+S+1,0)|row(R+S+1,1)|row(R+S+2,2)
    ref=(1<<ns)-1
    near=(1<<edge)-1
    high=total^near
    refj=sum(j(i) for i in bits(ref))
    refi=sum(j(i) for i in bits(ref^near))
    color_masks=[sum(1<<i for i in range(a,edge,3)) for a in range(3)]
    def occupation(v):
        return tuple((v&M).bit_count() for M in color_masks)
    def isbalanced(v):return occupation(v)==(R,)*3
    def grade(v):return sum(j(i) for i in bits(v))

    # Laplace expansion. All distributions of the three labels are included.
    parts=[]
    for e in range(2*R+1):
        for t in combinations(range(2*R),e):
            val=sum(i-R+1 for i in t)+R*(R-1)//2
            if val<=S:
                parts.append((val,e,sum(1<<(3*i) for i in t)))
    F=[defaultdict(int) for _ in range(S+1)]
    for (u,e,A),(v,f,B),(w,g,C) in product(parts,repeat=3):
        if e+f+g!=ns or u+v+w>S:continue
        out=A|(B<<1)|(C<<2)
        inside=total^out
        F[u+v+w][out,inside]=sign(out,inside)
    counts=[len(c) for c in F]
    assert any(not isbalanced(x) for q in F for x,y in q)

    @cache
    def shift(A,n):
        out=[]
        for i in bits(A):
            p=i+3*n
            assert p>=0
            if not (A>>p)&1:
                w=A^(1<<i)
                a,b=sorted((i,p))
                out.append((w|(1<<p),(-1)**((w>>a) & ((1<<(b-a))-1)).bit_count()))
        return out

    # Multiply the Laplace table by the square cross factor. For its component
    # C_w, w*C_w=-2*sum_{n=1}^w p_n(x)p_n(y) C_{w-n}.
    answer=[defaultdict(int) for _ in range(S+1)]
    for v,start in enumerate(F):
        levels=[start]
        for w in range(1,S+1-v):
            nxt=defaultdict(int)
            for n in range(1,w+1):
                for (A,B),c in levels[w-n].items():
                    for a,sa in shift(A,n):
                        for b,sb in shift(B,-n):
                            nxt[a,b]-=2*c*sa*sb
            assert all(z%w==0 for z in nxt.values())
            levels.append({q:z//w for q,z in nxt.items() if z})
        for w,table in enumerate(levels):
            for (A,B),z in table.items():
                assert A&near==A and grade(A)==refj+v+w
                assert all(x+y==2*R for x,y in zip(occupation(A),occupation(B)))
                answer[v+w][A,B]+=z
    def regroup(v):
        return (-1)**sum(i%3>k%3 for i in bits(v) for k in bits(v) if i<k)
    norm=regroup(ref)*regroup(near^ref)
    matrices=[]
    small=0
    for u,table in enumerate(answer):
        top=defaultdict(int)
        for (A,B),z in table.items():
            if z and isbalanced(A):
                degree=refi-grade(B&near)
                assert 0<=degree<=u
                if degree<u:
                    small+=1
                    assert (B&~near)!=high
                    continue
                assert (B&~near)==high
                b=B&near
                top[A,b]=z*regroup(A)*regroup(b)*norm
        rows=sorted({A for A,b in top})
        cols=sorted({b for A,b in top})
        assert len(rows)==len(cols)==sum(isbalanced(A) for A,B in F[u])
        M=[[top.get((r,c),0) for c in cols] for r in rows]
        d=det_mod(M)
        assert d
        print('Cut degree',u,'outer states',counts[u],'balanced rank',len(M),'det mod',P,d)
        matrices.append((rows,cols,M))
    assert small>0
    print('Below leading degree, nonzero entries',small)

    def value(v,variables,inside):
        value=1
        for a in range(3):
            powers=[(R-j(i) if inside else j(i)+R-1) for i in bits(v&color_masks[a])]
            value*=det_mod([[pow(x,t,P) for x in variables[a]] for t in powers])
        return value%P

    # Independent determinant evaluations and a direct product, without log
    # expansion, at eight sets of auxiliary variables.
    G=Random(1337)
    for case in range(8):
        X,Y=[[G.sample(range(1,P),R) for a in range(3)] for i in range(2)]
        coeff=[1]+S*[0]
        for a,b in product(range(3),repeat=2):
            for x,y in product(X[a],Y[b]):
                for _ in range(2+(a==b)):
                    for n in range(S,0,-1):
                        coeff[n]=(coeff[n]-x*y*coeff[n-1])%P
        norm=pow(value(ref,Y,False)*value(near^ref,X,True),-1,P)
        for u,(rows,cols,M) in enumerate(matrices):
            left=[value(r,Y,False) for r in rows]
            right=[value(c,X,True) for c in cols]
            v=sum(x*m*y for x,row0 in zip(left,M) for m,y in zip(row0,right))*norm%P
            assert v==coeff[u],(u,v,coeff)
    print('Direct Vandermonde and cross-product checks',8*(S+1))

def sizes():
    for s in range(1,400):
        a=10*s+15
        m=12*s+18
        b=m-a
        c=1-a
        R=2*s+2
        J=c+R
        k=3*a-1
        assert m-3+c-R+1>=0 and J+s<=-s-1
        B=s+2-(c+1-s)+1
        H=3*B+3-k
        assert B==2*H+2 and b-1>=2 and k==30*s+44
        if s>1:assert 3*(m-1)-1<=41*(s+1) and k<=41*(s+1)
    print('Size identities checked through s=399')

def many_jets():
    # Test the common annihilator and actual ranks in the different-point
    # argument. Work in the polynomial basis at affine nodes.
    count=0
    for lengths in [(1,1),(1,2),(2,4),(1,2,3),(4,5,2),(2,3,6,1)]:
        gs=[3*((l+2)//3) for l in lengths]
        r=len(gs)
        d=16*sum(lengths)+1
        nodes=[2,5,11,21][:r]
        jets=[]
        for x,l in zip(nodes,lengths):
            jets.extend([[comb(i,t)*pow(x,i-t,P)%P if i>=t else 0
                          for i in range(d+1)] for t in range(l)])
        assert rank([dict(enumerate(v)) for v in jets])==sum(lengths)
        vals=[sum((i+1)*v[j] for i,v in enumerate(jets))%P for j in range(d+1)]
        A=sum(lengths)
        assert rank([{j:vals[i+j] for j in range(d-A+1)} for i in range(A+1)])==A
        factor=[1]
        for x,l in zip(nodes,lengths):
            for _ in range(l):
                factor=[a-x*b for a,b in zip([0]+factor,factor+[0])]
        assert not any(sum(f*vals[i+j] for j,f in enumerate(factor))%P for i in range(d-A+1))
        for c in range(5):
            L=5*r
            U=sum(gs)+L+4
            # Multiplication by P followed by complementary variables.
            # Test that point jets through G_i+c have the advertised order.
            for x,g in zip(nodes,gs):
                # P expressed in (z-x).
                mult=[1]
                for a,b in zip(nodes,gs):
                    for _ in range(b):
                        mult=[(x-a)*t+w for t,w in zip(mult+[0],[0]+mult)]
                assert all(z==0 for z in mult[:g]) and mult[g]%P
                assert U-sum(gs)-L==4
                for h in range(g+c+1):
                    coeff=[comb(L,j)*mult[h-j] if 0<=h-j<len(mult) else 0 for j in range(L+1)]
                    # coeff[j] multiplies (x-y)^(L-j). Remaining four factors
                    # can be constant 1 on the affine chart.
                    assert not any(coeff[c+1:])
                    if h>=g:assert coeff[h-g]%P
                    count+=1
    print('Hermite and joint order checks',count)
    seen=0
    # Parameters for the extreme point counts and two length distributions
    # for every total through A=500.
    for A in range(2,501):
        for r in (2,A):
            for ls in ([A-r+1]+[1]*(r-1),[A//r+int(i<A%r) for i in range(r)]):
                gs=[3*((L+2)//3) for L in ls]
                G=sum(gs)
                for m in range(12*A+78,12*A+81):
                    D=3*((m-G-43)//3)
                    assert D>=5*r and 43<=m-G-D<=45
                    for L,g in set(zip(ls,gs)):
                        s=g+4
                        b=m-10*s-15
                        extra=G-g+6*(r-1)
                        assert s>=L and m>=12*s+18 and b-extra>=3
                        assert 30*s+44+3*extra<=30*A+221<=151*A
                        assert 36*A+230<=151*A
                        seen+=1
    print('Subspace size bounds',seen)

if __name__=='__main__':
    cut(4)
    sizes()
    many_jets()
    print('All checks passed.')
