"""Pole test by multiplication of edges without cumulants.
python -B -X utf8 poles.py .
"""
from itertools import combinations,permutations
from math import prod, factorial
import sympy as sp
from sympy.polys.rings import ring
from sympy import QQ
R,a,b=ring("a,b",QQ)
c=(1-a)*(1-2*b)
v=(1-a)**2*(1-4*b)+2*b*(b-a*a)
chi=2*(2-a)*c-v
X=[[(2,0,1)],[(1,0,1)],[(2,1,1)]]
T=[[(t,t,1)] for t in range(3)]
Wm=[(2,1,1),(1,0,2+a)]
Wp=[(2,3,1),(1,2,a-10),(0,1,24)]
def full(z,C,w):
    E=[[1,-1,1-a],[1,b-1,c],[1-a,-c,w]]
    n=len(z)
    M={(0,)*n:R.one}
    for i,j in combinations(range(n),2):
        D={}
        for r,f in M.items():
            for u in range(3-r[i]):
                for t in range(3-r[j]):
                    s=list(r);s[i]+=u;s[j]+=t
                    den=(z[i]-z[j])**(u+t)*factorial(u)*factorial(t)
                    s=tuple(s)
                    D[s]=D.get(s,R.zero)+f*E[u][t]*QQ(1,den)
        M=D
    def det(i,B,f,r):
        if not B:return M[r]*f
        g=R.zero
        for j,u in enumerate(B):
            for t,h,l in u:
                val=(-1)**j*f*l*z[i]**h*factorial(t)
                if val:g+=det(i+1,B[:j]+B[j+1:],val,r+(t,))
        return g
    return det(0,C,R.one,())
assert full((0,1,3),X,v)==QQ(35,54)*chi
assert full((0,1,3),T,v)==4-c*QQ(3,2)
M=sp.Matrix([[full(z,T,v).coeff(k) for k in (R.one,a,a*b)] for z in ((2,3,4),(1,2,4),(1,2,3))])
print(M,M.det())
assert M.det()==-4000
for C,points in [([Wm]+T,[(0,1,2,4),(1,2,4,7),(1,2,3,5)]),([Wm]+T+[Wp],[(0,1,2,3,5),(1,2,4,7,8),(0,2,3,8,11)])]:
    P=[full(z,C,v+chi).as_expr() for z in points]
    gb=sp.groebner(P,*R.symbols,domain=QQ,order='lex')
    print(len(C),[sp.total_degree(p) for p in P],list(gb))
    assert list(gb)==[1]
