"""Independent consistency tests. Exact integer/rational arithmetic only.

The kernel used here is the range of physical multiplication by (z1-z2)^2,
not the jet equations in blocks.py. The many-body map is applied to all
columns including center-of-mass descendants.
"""
from blocks import Q, Mat, pair, basis, degree, mass, cm_basis, relative_block, interval
from math import comb, factorial
from collections import defaultdict
from itertools import combinations, product
from functools import cache
if not __debug__: raise RuntimeError('Run with assertions enabled.')


@cache
def multiply_z(orbital, power):
    r,l = orbital
    return tuple(((r+power-j,l-j),comb(power,j)*factorial(l)//factorial(l-j))
                 for j in range(1+min(l,power)))


@cache
def independent_pair(d):
    B = basis(2,d)
    n = len(B)
    D = basis(2,d-2)
    K = Mat(n,len(D))
    for j,(u,v) in enumerate(D):
        for h in range(3):
            for (a,x),(b,y) in product(multiply_z(u,2-h),multiply_z(v,h)):
                if a==b: continue
                i=B.index(tuple(sorted((a,b))))
                K[i,j]+=(-1)**(h+int(a>b))*comb(2,h)*x*y
    G = Mat(n,n)
    for i,s in enumerate(B): G[i,i]=mass(s)
    E = Mat(n,n)
    for i in range(n): E[i,i]=1
    if D:
        Gram = K.transpose()*G*K
        assert Gram.rank()==len(D)
        P=E-K*Gram.solve(K.transpose()*G)
    else:
        P=E
    assert P==pair(d)
    return P


def act_pair(occupied, a, b, i, j):
    # Apply c^+_a c^+_b c_j c_i to the ordered determinant.
    order=list(occupied)
    sign=1
    for t in (i,j):
        if t not in order: return None,0
        p=order.index(t)
        if p%2: sign*=-1
        order.pop(p)
    for t in (b,a):
        if t in order: return None,0
        p=sum(t>s for s in order)
        if p%2: sign*=-1
        order.insert(p,t)
    return tuple(order),sign


def audit_full(k):
    d=k*(k-1)//2
    B,free,Y=cm_basis(k,d)
    by_label={v:i for i,v in enumerate(B)}
    n,r=len(B),len(free)
    H=Mat(n,n)
    for u,s in enumerate(B):
        for i,j in combinations(s,2):
            t=degree((i,j))
            T=basis(2,t)
            X=independent_pair(t)
            col=T.index((i,j))
            for v,(a,b) in enumerate(T):
                coef=X[v,col]
                if not coef: continue
                word,sgn=act_pair(s,a,b,i,j)
                if sgn: H[by_label[word],u]+=sgn*coef
    C=Mat(n,r)
    for i,entry in enumerate(Y):
        for j,z in entry.items(): C[i,j]=z
    A,M,_=relative_block(k,d)
    assert H*C==C*A
    print('independent kernel, full/relative intertwiner, N:',k,
          'matrix',n,'x',r,'all entries exact')


def test_pauli():
    # A generic transition with both k=i,j returns and k distinct.
    lo=tuple(range(6))
    hi=tuple(range(-3,0))
    T1={}
    T2={}
    for i,j in combinations(lo,2):
        for a,b in product(hi,lo):
            v=Q((13*(i+1)+7*j*j-11*a+9*b**2+3*a*b*j)%29-14,17)
            T1[a,b,i,j]=v
            T1[a,b,j,i]=-v
        for a,b in combinations(hi,2):
            T2[a,b,i,j]=Q((19*i*a+5*b-4*j+9*a*j)%13-6,15)
    for i in lo:
        for a,b in product(hi,lo): T1[a,b,i,i]=Q(0)
    def check(ps):
        total=Q(0)
        for bits in product((0,1),repeat=len(lo)):
            occ=tuple(i for i in lo if bits[i])
            weight=Q(1)
            for i in lo: weight*=ps[i] if bits[i] else (1-ps[i])
            out=defaultdict(Q)
            for i,j in combinations(occ,2):
                for a,b in product(hi,lo):
                    word,t=act_pair(occ,a,b,i,j)
                    if t: out[word]+=t*T1[a,b,i,j]
                for a,b in combinations(hi,2):
                    word,t=act_pair(occ,a,b,i,j)
                    if t: out[word]+=t*T2[a,b,i,j]
            total+=weight*sum(z*z for z in out.values())
        paired=Q(0)
        for i,j in combinations(lo,2):
            paired+=ps[i]*ps[j]*(
                sum(T2[a,b,i,j]**2 for a,b in combinations(hi,2))+
                sum((1-ps[b])*T1[a,b,i,j]**2 for a,b in product(hi,lo)))
        paired+=sum(ps[i]*sum(ps[j]*T1[a,j,i,j] for j in lo)**2
                    for a,i in product(hi,lo))
        assert total==paired
    check([Q(j+1,7) for j in lo])
    for bits in product((0,1),repeat=len(lo)): check(list(map(Q,bits)))
    print('Pauli return terms: 6 low + 3 upper orbitals, 64 determinants and one fractional product passed')


def exponential_negative_half_bounds():
    # Alternating series with decreasing terms.
    lo=sum(Q((-1)**j,2**j*factorial(j)) for j in range(26))
    hi=lo+Q(1,2**26*factorial(26))
    assert 0<lo<hi<1
    return lo,hi


def probe():
    lo,hi=exponential_negative_half_bounds()
    dl=8*lo**2-11*hi**3
    du=8*hi**2-11*lo**3
    assert Q(48860376773880,10**14)<dl<du<Q(48860376773882,10**14)
    factor=Q(49,72)*Q(28,87)
    assert Q(5228968017500,10**14)<factor*dl**2<factor*du**2<Q(5228968017501,10**14)
    print('coherent orbital depletion',interval(dl,16),interval(du,16))
    print('two commutators, F^2 coefficient lower bracket',
          interval(factor*dl**2,16),interval(factor*du**2,16))
    b=Q(28,87)
    assert b*(1-2*Q(8,11)+Q(4,7))==9*b/77
    print('mixed band difference',-9*b/77)
    assert Q(3,14)*259**2+1<Q(44,100)*256*257/2
    assert 1-Q(27,56)-Q(44,100)*Q(7,6)>0
    print('cap positivity margin',1-Q(27,56)-Q(44,100)*Q(7,6))


def exact_six_north_rank():
    from ideal_checks import bare_coefficient
    from flint import fmpz_mat
    # Six distinct nonnegative exponents of total 27. Alternation gives
    # all other coefficients by permutation signs.
    def exponents(s,k,lo=0):
        if k==1:
            if s>=lo: yield (s,)
            return
        for a in range(lo,(s-k*(k-1)//2)//k+1):
            for t in exponents(s-a,k-1,a+1):
                yield (a,)+t
    rows=[(-2,2),(-1,1),(-1,2)]+list(product(range(2),range(3)))
    columns=[I for I in combinations(rows,6) if sum(x for x,y in I)==-3]
    powers=list(exponents(27,6))
    assert (len(columns),len(powers))==(9,58)
    M=fmpz_mat([[bare_coefficient(I,v) for I in columns] for v in powers])
    assert M.rank()==7
    print('north six, full alternating coefficients, 58 x 9 exact rank 7')


def run():
    exact_six_north_rank()
    for d in range(-3,11): independent_pair(d)
    print('all two-particle projectors agree with the direct orthogonal complement for -3 <= d <= 10')
    for k in (2,3,4): audit_full(k)
    test_pauli()
    probe()


if __name__=='__main__': run()
