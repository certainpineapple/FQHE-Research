"""JK 六体支撑重新核验、七体低档、九边形和图构造检验。"""
from math import comb, prod
from itertools import permutations, product
from functools import cache
from balanced import P, determinant
import sympy as S

if not __debug__:
    raise RuntimeError("请勿关闭断言")

def times_linear(poly,x):
    return [(a-x*b)%P for a,b in zip([0]+poly,poly+[0])]

def rootdet(z,cols):
    # 每个电子的私有多项式在升幂基逐项微分，高端用反图权重。
    m=len(z)-1
    rows=[]
    for i,x in enumerate(z):
        coeff=[1]
        for j,y in enumerate(z):
            if i!=j:coeff=times_linear(coeff,y)
        row=[]
        for h,s in cols:
            if s>=0:
                row.append(sum(coeff[l]*comb(l,s)*pow(x,l+h,P)for l in range(s,m+1))%P)
            else:
                row.append(sum(coeff[l]*comb(m-l,-s)*pow(x,l+h,P)for l in range(m+s+1))%P)
        rows.append(row)
    return determinant(rows)

def lagrange(n,degree):
    # 0,...,n 上精确提取 t^degree
    out=[]
    for j in range(n+1):
        f=[1]
        for i in range(n+1):
            if i!=j:f=times_linear(f,i)[:degree+1]
        d=prod(j-i for i in range(n+1)if i!=j)
        out.append(f[degree]*pow(d,-1,P)%P)
    return out

def support():
    low=tuple((h,s)for h in range(-3,1)for s in range(-h,4))
    high=tuple((-h,-s)for h,s in reversed(low[:6]))
    sites=((0,1,2,3,5,9),(1,3,7,8,11,14))
    tails=((22,33,37,48,55,67,71,77,84,87),(15,18,19,35,45,53,79,83,88,94))
    for n,cols,D in [(10,low,80),(16,low+high,240)]:
        cs={q:lagrange(D,q) for q in (20,21)}
        mat=[]
        for a in sites:
            row=[]
            for b in tails:
                values=[rootdet([t*x%P for x in a]+list(b[:n-6]),cols)for t in range(D+1)]
                c={q:sum(x*y for x,y in zip(w,values))%P for q,w in cs.items()}
                assert c[20]==0
                row.append(c[21])
            mat.append(row)
        print('电子读数',n,'二十一档',mat,'行列式模',P,determinant(mat))
        assert determinant(mat)

def nonagon():
    # 9 个根取遍 109 域中的九次单位根。固定最后一人再乘 9。
    p=109
    assert all(p%a for a in range(2,11))
    z=[pow(16,i,p)for i in range(9)]
    assert len(set(z))==9 and pow(16,9,p)==1
    pairs=[(0,2),(1,3),(4,6),(5,7)]
    edges=[(i,j,1+int(i//2==j//2)) for j in range(9)for i in range(j) if (i,j) not in pairs]
    assert sum(w for i,j,w in edges)==36
    def amp(x):
        ans=1
        for i,j,w in edges:ans=ans*pow(x[j]-x[i],w,p)%p
        return ans
    value=9*sum(amp(x+(z[-1],))for x in permutations(z[:-1]))%p
    assert value==76
    print('九边形未归一对称和模 109',value)
    for k in range(5,10):
        counts=[t for t in product(range(k+1),repeat=5) if sum(t)==k]
        def degree(t):
            a,b,c,d,r=t
            return comb(k,2)+sum(comb(x,2) for x in t)-min(a,b)-min(c,d)
        low=min(map(degree,counts))
        assert low==[8,14,20,28,36][k-5]
        if k==9:
            assert [t for t in counts if degree(t)==low]==[(2,2,2,2,1)]
        print('图内部次数下界',k,low)

@cache
def parts(k,d):
    if k==1:return [()] if d==0 else []
    return [s+(i,) for i in range(d//k+1)for s in parts(k-1,d-k*i)]

def multiply(p,q):
    # 商环中 [i,0]=t^i, [0,j] 是三个额外方向，均被极大理想湮灭。
    out={}
    for (w,j),m in p.items():
        for (r,h),n in q.items():
            if (j and r+h) or (h and w+j):continue
            key=(w+r,j+h)
            out[key]=out.get(key,0)+m*n
    return {k:v for k,v in out.items()if v}

def six_to_seven():
    c=[{(i,0):v} if v else {} for i,v in enumerate([1,0,-15,40,-45,24,-5])]
    for i in (4,5,6):c[i][0,i]=1
    # 先加第七根 7，再把质心平移至 0。
    q=[]
    for i in range(2,8):
        p={}
        for j in range(min(i,6)+1):
            f=comb(6-j,i-j)-6*(comb(6-j,i-j-1)if i>j else 0)
            for key,v in c[j].items():p[key]=v*f
        q.append(p)
    def ringmat(d):
        rows=[(i,0)for i in range(d+1)if i!=1]+[(0,i)for i in [4,5,6]if i<=d]
        mat=[]
        for mon in parts(7,d):
            p={(0,0):1}
            for a,b in zip(mon,q):
                for _ in range(a):p=multiply(p,b)
            mat.append([p.get(i,0)for i in rows])
        return S.Matrix(mat).T
    for d in [0]+list(range(2,11)):
        m=ringmat(d)
        assert m.cols-m.rank()==(2 if d==10 else 0)
        if d==10:
            print('七人权十的幂序 c2..c7',parts(7,d))
            print('过六人条件的基',[list(v)for v in m.nullspace()])
    print('七人商次数 0 到 9 的核皆零，次数 10 恰为二维')

if __name__=='__main__':
    support()
    nonagon()
    six_to_seven()
    print('全部电子与图证书通过')
