"""Cross-check the pole test at m=4 with an intact 11-column determinant.
No internal/external factorization, exterior cutoff, or Laurent inversion.
"""
from functools import cache
from itertools import combinations
from math import prod
from pin_check import ROWS8,L,w1,w2,top,ext,det
from readout import bits, sign, add

if not __debug__:
    raise RuntimeError("Assertions required.")

# For m=4, mu=1, T=20.  Three negative shifts and eight active rows.
BULK=((-2,-2),(-1,-1),(-1,-2))
U=top[0][1]
def rows(t):
    return BULK+tuple((j+1,a) for j,a in t)
def weight(d,a,t):
    if a>0:
        return L(t+d-21,a)
    return prod(t-i for i in range(-a))

def Lterms():
    # Actual third-order physical replacement L(D); no right shifts here.
    r=rows(U)
    for i,(d,a) in enumerate(r):
        c={-2:2,-1:0,1:1,2:-2,3:1}[a]
        if c:
            yield c,r[:i]+((d+2,0),)+r[i+1:]

def compute(target):
    columns=[[(1,rows(t))] for _,t in w1+w2]+[[(c,rows(t)) for c,t in ext],list(Lterms())]
    basis=sorted(set(v for col in columns for c,r in col for v in r))
    N=11
    choices={}
    for x in target:
        for i,(d,a) in enumerate(basis):
            t=x-d
            c=weight(d,a,t) if a else prod(x-21-r for r in (1,2,3))
            choices[x,i]=[(j,t-j,c) for j in range(max(0,t-N+1),min(N-1,t)+1) if c]

    @cache
    def value(M,A,B):
        if not M:return 1
        # The last two permutations refer to the two Vandermondes.
        x=target[M.bit_count()-1]
        s=0
        for i in bits(M):
            for u,v,c in choices[x,i]:
                if ((A>>u)&1) and ((B>>v)&1):
                    a,b=A^(1<<u),B^(1<<v)
                    if a>b:a,b=b,a
                    s+=c*sign(M,i)*sign(A,u)*sign(B,v)*value(M^(1<<i),a,b)
        return s
    def term(r):
        I=[basis.index(x) for x in r]
        order=(-1)**sum(x>y for i,x in enumerate(I) for y in I[i+1:])
        n=(1<<N)-1
        return order*value(sum(1<<i for i in I),n,n)
    out=[sum(c*term(r) for c,r in col) for col in columns]
    value.cache_clear()
    return out

def main():
    for b,xs in enumerate(ROWS8):
        A={}
        minor=[]
        sel=[]
        for i,x in enumerate(xs):
            vec=compute(x+(19,20,21))
            assert vec[6]==2*(vec[5]-3*vec[4])
            if b==0:
                assert not any(vec[2:])
            else:
                assert not any(vec[:2])
            row=vec[2:6] if b else vec[:2]
            if add(A,row):
                minor.append(row)
                sel.append(i)
        target=4 if b else 2
        assert len(A)==target
        print('m=4 direct, rows',sel,'rank',len(A),'minor mod 65521',int(det(minor))%65521,flush=True)
    print("All direct 11-electron comparisons passed.")

if __name__=='__main__':
    main()

