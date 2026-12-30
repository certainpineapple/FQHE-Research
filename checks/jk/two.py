"""Exact local calculations for the two-level parent and density waves.
Run with Python 3 and SymPy. Only conversion of the angle uses floating point.
"""
from itertools import combinations
from math import prod, factorial, gcd, comb
from functools import cache
import sympy as sp


def planar():
    states = [a for a in combinations(range(13), 6)
              if sum(a) == 33 and all(sum(a[:k]) >= h for k,h in [(3,5),(4,12),(5,21)])]
    assert len(states) == 74
    # Rows of total degree 32 with at least one preimage.
    rows = {}
    for i,a in enumerate(states):
        for j,m in enumerate(a):
            if m == 0 or m-1 in a:
                continue
            b = a[:j] + (m-1,) + a[j+1:]
            rows.setdefault(b,[0]*len(states))[i] = m
    H = sp.Matrix(list(rows.values()))
    kernel = sp.Matrix.hstack(*H.nullspace())
    assert kernel.shape == (74,3)
    pivot = [(0,1,4,7,9,12),(0,1,4,7,10,11),(0,1,5,6,10,11)]
    W = kernel*kernel.extract([states.index(a) for a in pivot],range(3)).inv()
    assert H*W == sp.zeros(H.rows,3)
    assert W[states.index((0,1,5,6,9,12)),:] == sp.Matrix([[-7,0,0]])
    G = W.T*sp.diag(*(prod(factorial(m) for m in a) for a in states))*W
    scale = gcd(*(int(x) for x in G))
    G /= scale
    assert scale == 5688657838080000
    assert G == sp.Matrix([[6310260880,-1023932140,-470847300],
                           [-1023932140,322515319,103618725],
                           [-470847300,103618725,40166575]])
    rows = sp.Matrix([[8,55,9],[-20,283,49]])
    g = rows*G.inv()*rows.T
    ratio = sp.cancel(g.det()/(g[0,0]*g[1,1]))
    degrees = sp.N(180*sp.asin(sp.sqrt(ratio))/sp.pi,18)
    print("M=33 states, rank, nullity:",len(states),len(states)-kernel.cols,kernel.cols)
    print("Gram factor, matrix:",scale,G)
    print("sin^2(theta), degrees:", ratio, degrees)


def eight():
    t,s = sp.symbols("t s")
    U = sp.Matrix([[-2,0],[t-4,-2]])
    g = sp.Matrix([-2,t-4])
    def letter(i,c):
        return sp.Matrix([1,2*i+1])*sp.Matrix([[2*i,-1]]) if c=='R' else U
    def word(letters):
        y = g
        for i,c in enumerate(letters,1):
            y = letter(i,c)*y
        return sp.simplify(y)
    M = sp.Matrix.hstack(*map(word,["RRR","RDR","RRD","DDD"]))
    det = M.subs(t,3).col_join(M.subs(t,4)).det()
    assert det == -3264
    assert word("DDR") == 12*word("RRR")
    assert sp.simplify(word("RDD")+4*(word("RRR")+word("RRD"))) == sp.zeros(2,1)
    L = sp.Matrix([[16*(t-1),12*t-8,t*t],[16,12,s+t]])
    K = (L*sp.Matrix([[1,0,0,0],[0,1,0,0],[12,0,0,0]])).col_join(
         L*sp.Matrix([[0,0,1,0],[-4,0,-4,0],[0,0,0,1]]))
    assert sp.expand(K.det()-16*(12*t-8)*(12*s-8)*(2*t*s-t-s)) == 0
    print("Four local components, determinant:",M,det)
    print("Eight-particle test:",sp.factor(K.det()))


def lower():
    N,B,b,mu = 10,21,3,8
    vals = []
    for L in [9,10,11]:
        @cache
        def u(m,e):
            if m == L:
                return factorial(L)*comb(e,L)
            return (B+m+1-e)*u(m+1,e)-(B-e)*u(m+1,e+1)
        vals.append(sum(comb(b,i)*comb(b,j)*(-1)**h*comb(2,h)*
                        (u(mu,N+3+j+h)-u(mu,3+j+h))
                        for i in range(b+1) for j in range(b+1)
                        if (12+i+j-mu)%N == 0 for h in range(3)))
    print("N=10 L=9,10,11:",vals,[v%1201 for v in vals])
    assert [v%1201 for v in vals] == [70,907,661]


mod = 1000003
def inv(n): return pow(n, -1, mod)

def matched(xs,d,lows,ups,q,top=False):
    N=len(xs);m=N-1;a=d+2
    s=[sum(inv(x-y) for y in xs if x!=y)%mod for x in xs]
    rows=[[x**j for x in xs] for j in lows]+[
        [(x**j*s[i]-m*inv(a)*j*x**max(j-1,0))%mod for i,x in enumerate(xs)] for j in ups]
    @cache
    def edge(i,j,c,h):
        I=ups[i-len(lows)];J=ups[j-len(lows)]
        x=xs[c];y=xs[h]
        w=x**I*y**J-x**J*y**I
        if top:
            k=I+J-1
            w=(J-I)*(y-x)*inv(comb(2*a-2,k))*sum(comb(a-1,v)*comb(a-1,k-v)*x**v*y**(k-v)
                    for v in range(max(0,k-a+1),min(k,a-1)+1))
        return w*inv(q*(x-y)**2)%mod
    @cache
    def minor(A,B):
        if not A:return 1
        val=sum((-1)**k*rows[A[0]][c]*minor(A[1:],B[:k]+B[k+1:]) for k,c in enumerate(B))
        if A[0]>=len(lows):
            for j in range(1,len(A)):
                for k,h in combinations(range(len(B)),2):
                    val+=(-1)**(j+k+h)*edge(A[0],A[j],B[k],B[h])*minor(A[1:j]+A[j+1:],B[:k]+B[k+1:h]+B[h+1:])
        return val%mod
    return minor(tuple(range(N)),tuple(range(N)))


def vacancies():
    data=((0,1,5,8,10,14,21,30),3,tuple(range(2)),tuple(range(6)),2)
    both=matched(*data), matched(*data,top=True)
    print("Two vacancies, all spins and top only:", both)
    assert both == (115771,913809)


def contact_minors():
    z=sp.symbols('z')
    for k in (3,4):
        P=sp.prod(z-i for i in range(k))
        field=P.diff(z,2)/(2*P.diff(z))
        upper=P.diff(z,3)/(3*P.diff(z))
        polynomials=(field,sp.Integer(1),z*field,z,z**2*field,upper,z*upper)
        R=[[g.subs(z,i) for i in range(k)] for g in polynomials]
        if k==3:
            det=sp.Matrix([R[i] for i in (0,1,5)]).det()
            assert det==-9
            continue
        matrix=[]
        for last in (3,4):
            start=[R[i] for i in (0,1,2,last)]
            matrix.append([sp.Matrix(start[:j]+[[c*y for y in R[t]]]+start[j+1:]).det()
                           for j,t,c in ((1,5,1),(2,5,1),(3,6,last-2))])
        assert 3*sp.Matrix(matrix)==sp.Matrix([[-12,8,-100],[132,-88,-200]])
    print("Three- and four-body minors:",det,matrix)


if __name__ == '__main__':
    planar()
    eight()
    lower()
    vacancies()
    contact_minors()
