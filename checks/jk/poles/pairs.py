"""每对幂的有限联合矩与层内相邻两人的归一读数。"""
from math import prod, factorial, comb
from functools import cache
import sympy as S

a,b,e,f,x=S.symbols("a b e f x")

@cache
def M(i,j):
    return S.factor(sum((-1)**(j-k)*comb(i,k)*comb(j,k)*factorial(k)
        *prod(b-l*a*a for l in range(k))
        *prod(1-l*a for l in range(k,i))*prod(1-l*a for l in range(k,j))
        for k in range(min(i,j)+1)))

def coef(p,u,i):
    # 用步长为 a 的前向差分抽取 E_i 的系数。
    return S.cancel(sum((-1)**(i-k)*comb(i,k)*p.subs(u,a*k)
        for k in range(i+1))/(a**i*factorial(i)))

def one_pair(L,m):
    """只让完整一档中的第 m 和 m+1 行保持同尺度。其余行按顺序拉开。"""
    P=(f-e)*prod((e+m-i)*(f+m-i)/S.Rational((m-i)*(m-i+1))
        for i in range(L+1) if i!=m and i!=m+1)
    C=[[coef(coef(P,e,i),f,j) for j in range(L+1)] for i in range(L+1)]
    return S.factor(sum(M(i,j)*x**i*C[i][j]*(x-1)**(2*L-i-j)
        for i in range(L+1) for j in range(L+1))/(x-1)**(2*L))

def integer_candidates(L):
    return [(q,s) for q in range(1,2*L-1) for s in range(max(0,2*q-2*L+2),q+1)]

def at(p,q,s):
    return S.cancel(p.subs({a:S.Rational(1,q),b:S.Rational(s,q*q)}))

def crossing(L):
    """由联合矩直接算交界处的两个保留行。"""
    A=prod(1+e/j for j in range(1,L+1))
    C=[[coef(coef(A*A.subs(e,1-f),e,i),f,j) for j in range(L+1)] for i in range(L+1)]
    F=S.cancel(sum(M(i,j)*x**i*(C[i][j]-x*C[j][i])*(x-1)**(2*L-i-j)
        for i in range(L+1) for j in range(L+1))/(x-1)**(2*L))
    assert F.subs(x,0)==1
    assert S.cancel(S.diff(F,x).subs(x,0)+(L+1)**2
        +2*(A.subs(e,a)-1)/a+b*((A.subs(e,a)-1)/a)**2)==0
    # 用整数幂的三重二项式和检验含固定端的完整式 (16)。
    for q,s in integer_candidates(L):
        r=q-s
        D=q+r
        def factor_at(k):
            return A.subs(e,S.Rational(k,q))
        G=0
        for k in range(s+1):
            for u in range(r+1):
                for w in range(r+1):
                    j=k+u+w
                    c=(-1)**(D-j)*comb(s,k)*comb(r,u)*comb(r,w)
                    G+=c*factor_at(k+u)*factor_at(k+w)*(x**j-(-1)**D*x**(D+1-j))
        assert S.cancel(at(F,q,s)*(x-1)**D-G)==0
        leading=G.subs(x,1) if D%2 else S.diff(G,x).subs(x,1)
        assert leading>0
    return len(integer_candidates(L))
