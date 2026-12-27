"""Paper VIII, Eq. (26), exact rational specializations of the two determinants."""
from itertools import combinations
from math import prod, comb
from fractions import Fraction as Q
if not __debug__: raise RuntimeError("Enable assertions.")
def cauchy():
    for n in range(2,9):
        for a in range(1,n):
            b=n-a
            X=list(range(2,a+2))
            Y=list(range(10,10+b))
            z=list(range(20,20+n))
            delta=lambda X:prod(x-y for x,y in combinations(X,2))
            rows=[[Q(t**a,t-x) for t in z] for x in X]+[[Q(t**a,1-y*t) for t in z] for y in Y]
            from sympy import Matrix
            B=Q(Matrix(rows).det())
            lhs=(-1)**comb(b,2)*B/(delta(X)*delta(Y)*delta(z[::-1]))
            rhs=Q(prod(1-x*y for x in X for y in Y),prod(1-Q(x,t) for x in X for t in z)*prod(1-y*t for y in Y for t in z))
            assert lhs==rhs
    print("28 exact Cauchy determinant specializations, Eq. (26) OK")

if __name__ == "__main__":
    cauchy()
