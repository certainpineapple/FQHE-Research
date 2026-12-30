"""确定性的有理数与有限域证书。运行 python -B verify.py。"""
from itertools import combinations, combinations_with_replacement
import sys
import sympy as S
from blocks import block
from pairs import crossing, M, a, b, x, one_pair, integer_candidates, at
from poles16 import MOD, X, Y, jk, hc, det, mixed_values, ten_values

def low():
    print("一至二阶微分的边界值")
    u=block((0,1,3),[(0,0),(1,0),(1,1)])
    assert S.expand(u-7*(b+3)/6)==0
    print(" D0(L=1)",u)
    z=(0,1,2,3,4,6)
    v=at(block(z,[(t,j) for t in range(3) for j in range(t+1)]),2,2)
    assert v==-S.Rational(15608453,6912)
    print(" D0(L=2,q=s=2)",v)

def check_edges():
    print("四层，首六人及其两行留数")
    alpha,beta=M(3,3),M(3,2)
    print(" alpha",alpha)
    print(" beta",beta)
    z=(0,1,2,3,4,6)
    p=block(z,X)
    for u,g in [(2,S.Rational(3,2)),(-5,12)]:
        d=S.gcd(p.subs(a,u),(alpha+2*g*beta).subs(a,u))
        assert d==1
        print(f" gcd at a={u}, g={g}",d)
    v=block((1,2,4,7),[(1,0),(2,0),(2,1),(3,2)],2).subs(a,2)
    d=S.gcd(v,beta.subs(a,2))
    assert d==1
    print(" residual a=2",v)
    print(" gcd(residual,beta)",d)
    y=one_pair(3,0)
    assert S.cancel(y*(x-1)**5).subs(x,1).expand()==(-beta/6).expand()
    print(" (x-1)^5 coefficient divided by beta",
        S.cancel(S.cancel(y*(x-1)**5).subs(x,1)/beta))
    print(" (q,s) | D[-1](z) | third order pole in Y")
    for q,s in integer_candidates(3):
        value=at(p,q,s)
        assert at(alpha,q,s)==at(beta,q,s)==0
        assert (value==0)==(q==1)
        residue=S.cancel(at(y,q,s)*(x-1)**3).subs(x,1)
        assert (residue!=0)==(2*q-s>2)
        print(f" {(q,s)} | {value} | {residue}")

def readings():
    print("四层，四人一整档的读数")
    Z=[z for z in combinations(range(1,9),4) if z[0]==1 and z[-1]>=7][:10]
    print(" Z",Z)
    fs=[S.Poly(block(z,Y),a,b,domain="QQ") for z in Z]
    for z,poly in zip(Z,fs):
        for step,fn in [(0,jk),(1,hc)]:
            value=at(poly.as_expr(),1,step)
            assert (int(value.p)*pow(int(value.q),-1,MOD))%MOD==fn(z,Y)
    print(" 四人联合矩在两个单位幂上与直接展开相符")
    mon=sorted(set().union(*(p.monoms() for p in fs)))
    def mat(fs,mon):
        return S.Matrix([[p.coeff_monomial(m) for m in mon] for p in fs])
    T=mat(fs,mon)
    W,pivot=T.rref()
    assert len(pivot)==10
    print(" monomials",mon)
    print(" 10x12 rank",len(pivot))
    print(" nonpivot RREF columns",[(mon[i],list(W[:,i])) for i in range(len(mon)) if i not in pivot])
    h=[S.Poly.from_dict(dict(zip(mon,v)),a,b,domain='QQ') for v in W.tolist()]
    prods=[p*q for p,q in combinations_with_replacement(h,2)]
    mon2=sorted(set((i+k,j+l) for i,j in mon for k,l in mon))
    B=mat(prods,mon2)
    U,piv=B.rref()
    print(" quadratic matrix",B.shape,"rank",len(piv))
    for m in [(0,0),(1,0),(0,1)]:
        i=mon2.index(m)
        assert i in piv
        row=U[piv.index(i),:]
        assert list(row)==[int(j==i) for j in range(len(mon2))]
        print(" unit row",m,"OK")

def extremes():
    assert S.isprime(MOD)
    print("四层，(1,0) 与 (1,1) 的极端档，模",MOD)
    for func in (mixed_values,ten_values):
        p,q=func(jk),func(hc)
        d=det([p[:2],q[:2]])
        assert d and p[0] and q[0]
        print("",func.__name__,p,q,"minor",d)
    print("证书通过")

if __name__=="__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    low()
    check_edges()
    readings()
    print("双档矩与三重二项式和核对，各 L=1,2,3,4 的整数点数",[crossing(L) for L in range(1,5)])
    extremes()
