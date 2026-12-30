"""球面列的联合矩，前后不交换求值顺序。"""
from math import factorial, comb, prod
from itertools import combinations, permutations
from functools import cache
import sympy as S
from sympy.polys.rings import ring
R,a,b=ring("a,b", S.QQ)
A,B=S.symbols("a b")

def moments(z, L, multiplicity=0, aa=a, bb=b):
    n=len(z)
    c={}
    for i in range(n):
        for u in range(1,L+1):
            inv=sum(S.QQ(1,(z[i]-z[j])**u) for j in range(n) if i!=j)
            if multiplicity:
                inv+=S.QQ(multiplicity,z[i]**u)
            c[i,u]=(-aa)**(u-1)*factorial(u-1)*inv
            for j in range(i+1,n):
                for v in range(1,L+1):
                    c[i,u,j,v]=(-1)**(u-1)*bb*aa**(u+v-2)*S.QQ(factorial(u+v-1),(z[i]-z[j])**(u+v))
    @cache
    def moment(t):
        if not any(t): return R.one
        i=next(i for i,x in enumerate(t) if x)
        h=list(t)
        ans=R.zero
        for u in range(1,t[i]+1):
            h[i]=t[i]-u
            p=comb(t[i]-1,u-1)
            ans+=c[i,u]*p*moment(tuple(h))
            for j in range(i+1,n):
                for v in range(1,t[j]+1):
                    h[j]=t[j]-v
                    ans+=p*comb(t[j],v)*c[i,u,j,v]*moment(tuple(h))
                h[j]=t[j]
        return ans
    return moment

def block(z,cols,multiplicity=0,aa=a,bb=b):
    """每列 (t,j) 表示 z^j C_t。相同的微分排列共用一次联合矩。"""
    n=len(z)
    assert n==len(cols)
    moment=moments(z,max(t for t,j in cols),multiplicity,aa,bb)
    def term(order):
        sign=(-1)**sum(i>j for i,j in combinations(order,2))
        return sign*prod(u**cols[i][1] for u,i in zip(z,order))*moment(tuple(cols[i][0] for i in order))
    return sum(term(order) for order in permutations(range(n))).as_expr()
