"""Four unpaired particles in B07. The variable t is gamma_p.
Adapted from the local two-hole calculation (pair_var.py, var.py and upper.py).
All k>=6 are covered symbolically. For k=3,4,5 select minors at 10/7
then check their signs on the whole interval t>=4/3.
"""
from itertools import product
import sympy as s
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

k,L,t=s.symbols('k L t')
def calc(parity):
    patterns=[(1,1,1,1),(2,1,1),(2,2)]
    def idx(orders,a):
        return tuple(sorted(zip(orders,a),key=lambda x:(-x[0],x[1])))
    def val(A,a):
        if (sum(a)-parity)%2:return 0
        return s.Symbol('y'+''.join(str(i)+str(j) for i,j in idx(A,a)))
    def values(r):return product(range(3),repeat=r)
    V=sorted({val(A,a)for A in patterns for a in values(len(A))}-{0},key=str)
    E={}
    def put(eq):
        e=s.expand(eq)
        if not e:return
        E[e]=1
    # Moment with three single marks.
    for p in [(1,1,1)]:
        for a in values(len(p)):
            eq=0
            for i in range(len(p)):
                P=list(p);P[i]+=1;eq+=t*val(P,a)
            for j in [0,2]:eq+=val(p+(1,),a+(j,))
            put(eq)
    # Collision with one double and unmarked
    for p in [(1,1),(2,)]:
        for a in values(len(p)):
            P=(2,)+p
            b=k-len(P)
            for d in range(5):
                eq=0
                for i in range(3):
                    A=(i,)+a
                    q=(k-L-sum(A))/2
                    if i==d:eq+=(b-q)*val(P,A)
                    if i+2==d:eq+=q*val(P,A)
                    if i+1==d:
                        for j,x in enumerate(A):
                            if x<2:
                                new=list(A);new[j]+=1
                                eq-=(x+1)*val(P,new)
                    if 0<=d-i<3:eq-=1*val((1,1)+p,(i,d-i)+a)
                put(eq)
    A=s.linear_eq_to_matrix(list(E),V)[0]
    return V,A

def reduce(C):
    A=C.copy()
    while True:
        opts=[(s.count_ops(A.row(i))+s.count_ops(A.col(j)),i,j) for (i,j),v in A.todok().items() if v.is_Rational and v]
        if not opts:break
        c,i,j=min(opts)
        x=A[i,j]
        p,q=A.row(i),A.col(j)
        p.col_del(j);q.row_del(i)
        A.row_del(i);A.col_del(j)
        A=(A-q*p/x).applyfunc(s.expand)
    return A[[i for i in range(A.rows) if not A.row(i).is_zero_matrix],:]

def proof(par):
    _,A=calc(par)
    D=reduce(A)
    print('parity',par,'initial matrix',A.shape,'constant-pivot reduction',D.shape)
    assert D.shape==[(11,5),(11,3)][par]
    u,x,z=s.symbols('u x z')
    for i in range(par,8,2):
        I=[0,1,2,3,4] if par==0 else ([0,3,7] if i==1 else [0,1,5])
        det=D[I,:].det(method='domain-ge')
        # i<6: k-L=i, L>=6-i. Otherwise k-L>=i and L>=0.
        a=i+(x if i>=6 else 0)
        b=u+max(0,6-i)
        v=s.Poly(det.subs({L:b,k:b+a,t:s.Rational(4,3)+z}),u,x,z)
        assert v.TC()!=0 and all(c*v.TC()>0 for c in v.coeffs())
        print('k-L',i if i<6 else '>='+str(i),'rows',I,'nonzero coefficients',len(v.coeffs()),'constant',v.TC())

def finite(K, spin):
    parity = (K-spin) % 2
    V, M = calc(parity)
    allowed = []
    for col, symbol in enumerate(V):
        word = str(symbol)
        b = K-(len(word)-1)//2
        twice_q = K-spin-sum(map(int, word[2::2]))
        if 0 <= twice_q <= 2*b:
            allowed.append(col)
    A = M[:, allowed].subs({k:K, L:spin})
    test = A.subs(t, s.Rational(10,7))
    ids = list(test.rref()[1])
    I = list(test[:, ids].T.rref()[1])
    if ids:
        det = A.extract(I,ids).det(method="domain-ge")
        z = s.Symbol('z')
        poly = s.Poly(det.subs(t,z+s.Rational(4,3)),z)
        assert poly.TC() and all(x*poly.TC() > 0 for x in poly.coeffs())
    return A.cols-len(ids)


def small_bounds():
    for K,target in [(3,[0,2,1,0]), (4,[2,1,1,0,0]), (5,[0,1,0,0,0,0])]:
        actual=[finite(K,i) for i in range(K+1)]
        assert actual == target,(K,actual)
        print('k',K,'upper multiplicities',actual,flush=True)



if __name__=='__main__':
    small_bounds()
    proof(0)
    proof(1)
    print('all upper-bound certificates passed')
