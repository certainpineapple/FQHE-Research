"""四层 JK 真实局域支撑的选择泛函证书，纯整数。"""
from math import comb, isqrt, prod
from random import Random

P=65521
if not __debug__:raise RuntimeError("禁止关闭断言")
assert all(P%k for k in range(2,isqrt(P)+1))

def labels(k,total):
    # 列为 (位移 h, 导数阶 b)，h>=-b。位移按升序。
    def rec(n,s,h,b):
        if not n:
            if not s:yield ()
            return
        for u in range(h,s//n+1):
            for j in range(max(-u,b if u==h else 0),4):
                for t in rec(n-1,s-u,u,j+1):
                    yield ((u,j),)+t
    return list(rec(k,total,-3,3))

def determinant(cols):
    A=[list(v) for v in cols];d=1
    for j,row in enumerate(A):
        if row[j]==0:
            k=next((a for a in range(j+1,len(A)) if A[a][j]),None)
            if k is None:return 0
            A[j],A[k]=A[k],A[j]
            row=A[j]; d=-d
        d=d*row[j]%P
        inv=pow(row[j],-1,P)
        for i in range(j+1,len(A)):
            q=A[i][j]*inv%P
            if q:
                for l in range(j+1,len(A)): A[i][l]=(A[i][l]-q*row[l])%P
    return d

def evaluate(k,c,tt):
    keys=set().union(*tt)
    vals={}
    for b in range(4):
        v=[comb(i+b+1,b+1)*c[k-i-b-1]%P if i<k-b else 0 for i in range(k)]
        for h in range(-b,max(w for w,t in keys if t==b)+1):
            if (h,b) in keys:vals[h,b]=v
            v=[(x-v[-1]*q)%P for x,q in zip([0]+v[:-1],c[:0:-1])]
    fixed=sorted(set.intersection(*map(set,tt)))
    # 每个行列式把公共列移到最前。忽略的符号仅依赖列集。
    fac=1
    for key in fixed:
        base=vals.pop(key)
        idx=next((i for i,a in enumerate(base)if a),None)
        if idx is None:return [0]*len(tt)
        fac=fac*(-1)**idx*base[idx]%P
        inv=pow(base.pop(idx),-1,P)
        for lab in vals:
            w=vals[lab]
            q=w.pop(idx)*inv%P
            if q:vals[lab]=[(y-q*x)%P for y,x in zip(w,base)]
    return [fac*determinant([vals[lab] for lab in ls if lab in vals])%P for ls in tt]

if __name__=='__main__':
    k=20
    target=4*comb(5,2)-5*6
    tt=labels(k,target)
    rect=tuple(sorted((a-b,b) for a in range(5) for b in range(4)))
    assert len(tt)==140 and rect in tt
    rng=Random(9014)
    mat=[evaluate(k,[1]+[rng.randrange(P)for _ in range(k)],tt) for _ in tt]
    det=determinant(mat)
    print("20 人平衡读数，位移和",target,"形式列数",len(tt),"公共列",len(set.intersection(*map(set,tt))),"矩形列编号",tt.index(rect)+1,"模数",P,"行列式",det)
    assert det
