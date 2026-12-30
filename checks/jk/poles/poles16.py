"""四层闭壳两端的 JK / HC 读数。可单独执行，使用 65521 上的有限域。"""
from itertools import combinations
from math import prod, comb, factorial

MOD = 65521

def falling(k,t):
    return prod(k-i for i in range(t))

def det(A):
    A=[list(row) for row in A]
    d=1
    for i in range(len(A)):
        j=next((j for j in range(i,len(A)) if A[j][i]%MOD),None)
        if j is None: return 0
        if j!=i:
            A[i],A[j]=A[j],A[i]
            d=-d
        d=d*A[i][i]%MOD
        inv=pow(A[i][i],-1,MOD)
        for k in range(i+1,len(A)):
            r=A[k][i]*inv%MOD
            for h in range(i,len(A)):
                A[k][h]=(A[k][h]-r*A[i][h])%MOD
    return d%MOD

def jk(z,cols):
    def c(u,t):
        ds=[pow(u-v,-1,MOD) for v in z if v!=u]
        return factorial(t)*sum(prod(a) for a in combinations(ds,t))
    return det([[u**j*c(u,t) for t,j in cols] for u in z])

def hc(z,cols):
    # 同时展开列行列式和共享 Vandermonde。两个掩码依次表示已取列、已取单项式。
    n=len(z)
    p={(0,0):1}
    for u in z:
        W=[(1<<i,1<<k, falling(k,t)*pow(u,j+k-t,MOD)%MOD)
           for i,(t,j) in enumerate(cols) for k in range(t,n)]
        q={}
        for (A,B),v in p.items():
            for I,J,a in W:
                if A&I or B&J or not a:continue
                key=(A|I,B|J)
                neg=((A//I).bit_count()+(B//J).bit_count())%2
                q[key]=(q.get(key,0)+(-1 if neg else 1)*v*a)%MOD
        p=q
    den=prod(v-u for u,v in combinations(z,2))
    return p.get((2**n-1,2**n-1),0)*pow(den,-1,MOD)%MOD

X=[(t,j) for t in range(1,4) for j in range(t)]
Y=[(t,t) for t in range(4)]

def mixed_values(fn):
    # 全部 n=4 的两极首项。在上极将 E_t 换成 (15-E) 下降阶乘。
    choices=list(combinations(range(4),2))
    I=[[(-1)**j*comb(i,j)*falling(15-j,i-j) if i>=j else 0 for i in range(4)] for j in range(4)]
    def row(z):
        return [fn(z,X+[Y[i] for i in c]) for c in choices]
    def mix(v,w):
        ans=0
        for c,u in zip(choices,v):
            other=[i for i in range(4) if i not in c]
            for d,t in zip(choices,w):
                D=det([[I[j][i] for i in other] for j in d])
                ans+=(-1)**(sum(c)-1)*u*t*D
        return ans%MOD
    A=row((0,1,2,3,4,5,6,8))
    B=row((0,1,2,3,4,5,7,9))
    return [mix(A,A),mix(A,B),mix(B,B)]

def ten_values(fn):
    return [fn(z,X+Y) for z in ((0,1,2,3,4,5,6,7,8,10),(0,1,2,3,4,5,6,7,9,11))]

if __name__=="__main__":
    for func in (mixed_values,ten_values):
        for fn in (jk,hc):
            print(func.__name__,fn.__name__,func(fn),flush=True)
