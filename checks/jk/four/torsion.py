"""四层 JK，七人和八人最高次界。纯有理数，独立运行，无外部数据。"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, gcd
from sympy.polys.rings import ring
from sympy import QQ
if not __debug__:
    raise RuntimeError("请勿使用 -O")

def minors(k):
    """按 F^(4) 取余，列 F^(3),...,F 的倍数。所有导数已除去非零常数。"""
    R,*xs = ring(','.join('c%d'%j for j in range(k,1,-1)),QQ)
    c=[R.one,R.zero]+list(reversed(xs))
    r=k-4
    def derivative(j):
        # 升幂，首一
        return [c[i]*comb(k-i,j)/comb(k,j) for i in range(k-j,-1,-1)]
    G=derivative(4)[:-1]
    def mulz(a):
        return [v-a[-1]*w for v,w in zip([R.zero]+a[:-1],G)]
    def red(p):
        v=[R.zero]*r
        for a in reversed(p):
            v=mulz(v)
            v[0]+=a
        return v
    cols=[]
    for j in range(3,-1,-1):
        v=red(derivative(j))
        for i in range(r):
            cols.append((k-j+i,v))
            v=mulz(v)
    @cache
    def det(labels):
        if not labels:return R.one
        n=len(labels)
        return sum((-1)**(n-1-i)*cols[lab][1][n-1]*det(labels[:i]+labels[i+1:])
                   for i,lab in enumerate(labels))
    blocks={}
    for idx in combinations(range(len(cols)),r):
        wt=sum(cols[j][0] for j in idx)-comb(r,2)
        x=det(idx)
        if x:blocks.setdefault(wt,[]).append(x)
    det.cache_clear()
    return blocks

def certificate(k):
    wtlist=tuple(range(k,1,-1))
    # 在同一加权次数内，c2,c3,... 中第一个不同的指数较小者为首项。
    # 每个指数用 8 比特。S 对最重不超过两倍最重原生成元，指数 <128。
    def pack(t):
        assert all(0<=i<128 for i in t)
        return sum(a<<(8*i) for i,a in enumerate(t))
    @cache
    def unpack(n):
        return tuple((n>>(8*i))&255 for i in range(k-1))
    def weight(n):
        return sum(j*x for j,x in zip(wtlist,unpack(n)))
    H=sum(128<<(8*i) for i in range(k-1))
    def divides(p,m):
        return ((m+H-p)&H)==H
    def lcm(a,b):
        return pack(tuple(max(x,y) for x,y in zip(unpack(a),unpack(b))))
    def convert(f):
        g=f.clear_denoms()[1]
        return {pack(m):int(cf) for m,cf in g.items()}
    def primitive(f):
        if not f:return f
        g=gcd(*f.values())
        if f[min(f)]<0:g=-g
        if g!=1:f={m:v//g for m,v in f.items()}
        return f
    basis={}
    def cancel(f,q,t):
        # 清除 f 中 t 项，允许乘非零整数。
        a=f[t];u=basis[q];b=u[q]
        d=gcd(a,b);m=b//d;n=a//d
        if m!=1:f={v:w*m for v,w in f.items()}
        for key,val in u.items():
            x=key+t-q
            y=f.get(x,0)-n*val
            if y:f[x]=y
            elif x in f:del f[x]
        assert t not in f
        return f
    @cache
    def divisor(m):
        return next((p for p in basis if divides(p,m)),0)
    def reduce(f):
        while f:
            t=min(f)
            q=divisor(t)
            if not q:break
            f=cancel(f,q,t)
        return primitive(f)
    D=minors(k)
    assert max(D)<128
    print('k',k,'非零最大子式',sum(map(len,D.values())),'加权次数',min(D),max(D))
    for d in sorted(D):
        for poly in D[d]:
            u=convert(poly)
            assert all(weight(m)==d and sum(unpack(m))>=k-4 for m in u)
            g=reduce(u)
            if not g:continue
            t=min(g)
            assert weight(t)==d and all(not divides(t,p) for p in basis)
            basis[t]=g
            divisor.cache_clear()
    # 逐个最小公倍式检验 Buchberger 判据。
    # 较小公倍式的边已成立，互素的边用乘积判据。每个公倍式只需连通。
    pairs=sorted({lcm(a,b) for a,b in combinations(basis,2)},key=lambda m:(weight(m),m))
    checked=0
    for z in pairs:
        nodes=[a for a in basis if divides(a,z)]
        seen={nodes[0]}
        while len(seen)<len(nodes):
            old=len(seen)
            for b in nodes:
                if b in seen:continue
                if any(lcm(a,b)!=z or a+b==z for a in seen):
                    seen.add(b)
            if old==len(seen):
                a=nodes[0]
                b=next(v for v in nodes if v not in seen)
                assert lcm(a,b)==z
                f={u+z-a:v for u,v in basis[a].items()}
                assert not reduce(cancel(f,b,z))
                checked+=1
                seen.add(b)
    print('首项数',len(basis),'公倍式数',len(pairs),'显式归零的 S 对数',checked)
    # 若 m 在标准单项式中且逐变量乘一次都进入首项理想，
    # 则每个指数加一必出现在某个基的首项里。
    choices=[sorted({unpack(p)[i]-1 for p in basis if unpack(p)[i]}) for i in range(k-1)]
    tops=[]
    for v in product(*choices):
        t=pack(v)
        if divisor(t):continue
        if all(divisor(t+(1<<(8*i))) for i in range(k-1)):
            tops.append(v)
    assert all(sum(v)==k-5 for v in tops)
    assert len(tops)=={7:8,8:21}[k]
    assert max(weight(pack(v)) for v in tops)==k*(k-5)
    print('标准单项式中被各变量同时湮灭的项，总数',len(tops),'通常次数',k-5)
    print('按权计数',sorted(Counter(weight(pack(v))for v in tops).items()))
    print('指数顺序 c_k 至 c_2',sorted(tops))
    unpack.cache_clear()
    divisor.cache_clear()

if __name__=='__main__':
    for k in (7,8):certificate(k)
    print('全部 Gröbner 与次数断言通过')
