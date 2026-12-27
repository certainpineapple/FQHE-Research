"""Finite pole matrices for a first derivative in the highest CF shell."""
from functools import cache
from itertools import combinations
from collections import defaultdict
from pin_check import L,w1,w2,top,ext,sign as parity
from readout import sign,bits,det_mod,add,labels,row,P

if not __debug__:
    raise SystemExit('Assertions must be enabled.')

S=tuple((j,a) for j in [-3,-2] for a in [1,2,3])
A0=list(combinations(S[3:],1))
A0=[S[:3]+a for a in A0]
A1=[S[:3]+((-1,a),) for a in (1,2,3)]+[x+y for x in combinations(S[:3],2)
                                                     for y in combinations(S[3:],2)]
DX=[(2,w1[0][1]),w1[1]]

def shift(t,m):
    for i,(j,a) in enumerate(t):
        u=t[:i]+((j+m,a),)+t[i+1:]
        if len(set(u))==len(u):
            yield parity(u),tuple(sorted(u))
def split(terms,surplus):
    ranks=A1 if surplus else A0
    V={c:defaultdict(int) for c in ranks}
    for x0,rows in terms:
        whole=S+rows
        for out in ranks+A0 if surplus else ranks:
            if not set(out)<=set(whole): continue
            within=tuple(a for a in whole if a not in out)
            assert len(within)==10
            factor=x0*parity(out+within)
            if not surplus or out in A1:
                V[out][within]+=factor
            else:
                for y,v in shift(out,1):
                    assert v in A1
                    for z,w in shift(within,-1):
                        V[v][w]-=2*factor*y*z
    return [{k:c for k,c in v.items() if c} for v in V.values()]

def local(target,cols):
    # Local coordinate x=1/z. A row (j,a) takes x^u to L_a(j-u) x^(u-j).
    labels=sorted({i for c in cols for s in c for i in s})
    choices={}
    for x in target:
        for i,(j,a) in enumerate(labels):
            b=x+j
            c=L(-x,a)
            choices[x,i]=[(y,b-y,c) for y in range(max(0,b-9),min(9,b)+1)]
    @cache
    def calculate(I,A,B):
        if not I:return 1
        x=target[I.bit_count()-1]
        v=0
        for i in bits(I):
            for a,b,c in choices[x,i]:
                if (A>>a)&1 and (B>>b)&1:
                    m,n=A^(1<<a),B^(1<<b)
                    if m>n:m,n=n,m
                    v+=sign(I,i)*sign(A,a)*sign(B,b)*c*calculate(I^(1<<i),m,n)
        return v
    def entry(t):
        assert 90-sum(j for j,a in t)==sum(target)
        return calculate(sum(1<<labels.index(q) for q in t),1023,1023)
    out=[sum(c*entry(t) for t,c in col.items()) for col in cols]
    calculate.cache_clear()
    return out

def tests():
    yield 93,[split([t],False)[0] for t in w2]+[split(ext,False)[0]]
    yield 94,split(DX,False)+[split([w1[0]],False)[0]]
    yield 95,split(DX,True)+[split(top,False)[0]]
    yield 94,split([w1[0]],False)+split([w1[1]],False)
    yield 95,split([w1[0]],True)+split([w1[1]],True)+split(top,False)

def find():
    # deterministic low-prefix search for a witness
    from random import Random
    g=Random(17)
    for n,(degree,cols) in enumerate(tests()):
        if n==3:g=Random(17)
        piv=[]
        M=[]
        A={}

        candidates=[]
        for xs in combinations(range(22),10):
            if sum(xs)!=degree:continue
            S=0
            shifts=[-2,-1,-1,0,0,0,1,1,1,2]
            B=[]
            for i,x in enumerate(xs):
                S+=x-2*i-shifts[i]
                B.append(S)
            if min(B)<0 or max(B)>5:continue
            candidates.append((g.random()+.01*sum(B),xs))
        for _,xs in sorted(candidates):
            v=local(xs,cols)
            if add(A,v):
                piv.append(xs); M.append(v)
                print(degree,len(piv),xs,flush=True)
                if len(piv)==len(cols):break
        print('witness',degree,piv,'rank',len(A),'width',len(cols),
              'mod',det_mod(M) if len(M)==len(cols) else list(A),flush=True)

ROWS=[
    [(0, 1, 3, 4, 9, 10, 14, 15, 17, 20),
     (0, 1, 2, 6, 7, 11, 13, 16, 18, 19),
     (0, 1, 2, 5, 8, 11, 13, 15, 18, 20),
     (0, 1, 3, 6, 7, 11, 13, 14, 18, 20)],
    [(0, 2, 3, 4, 8, 11, 13, 16, 17, 20),
     (0, 1, 2, 6, 9, 10, 14, 15, 17, 20),
     (0, 1, 2, 7, 8, 11, 12, 15, 18, 20),
     (0, 1, 2, 6, 9, 10, 14, 15, 18, 19)],
    [(0, 1, 2, 6, 9, 11, 12, 15, 19, 20),
     (0, 2, 3, 5, 7, 11, 13, 16, 17, 21),
     (0, 1, 2, 6, 9, 10, 13, 16, 18, 20),
     (0, 1, 3, 6, 7, 11, 14, 15, 18, 20),
     (0, 2, 3, 5, 8, 10, 13, 16, 17, 21),
     (0, 1, 2, 6, 8, 11, 14, 16, 18, 19),
     (0, 2, 3, 4, 8, 11, 13, 17, 18, 19),
     (0, 1, 3, 5, 9, 12, 13, 14, 17, 21),
     (0, 1, 4, 5, 8, 10, 14, 16, 18, 19),
     (0, 1, 5, 6, 7, 9, 13, 16, 18, 20),
     (0, 1, 4, 5, 7, 11, 15, 16, 17, 19),
     (0, 2, 4, 5, 7, 11, 12, 16, 18, 20),
     (0, 1, 3, 6, 9, 11, 13, 15, 17, 20)]
]


ROWS7=[(0,1,2,5,8,10,13),(0,1,2,5,8,11,12),(0,1,2,5,9,10,12)]

ROWS.extend([
    [(0, 1, 2, 6, 8, 11, 14, 15, 17, 20),
     (0, 2, 3, 5, 7, 11, 13, 15, 18, 20),
     (0, 1, 2, 6, 9, 11, 13, 15, 18, 19),
     (0, 1, 4, 5, 8, 10, 13, 16, 17, 20),
     (0, 1, 3, 6, 8, 11, 13, 15, 17, 20),
     (0, 1, 4, 5, 7, 12, 13, 15, 18, 19)],
    [(0, 1, 3, 5, 8, 11, 13, 15, 19, 20),
     (0, 1, 2, 7, 8, 11, 13, 15, 17, 21),
     (0, 2, 3, 4, 9, 10, 13, 15, 19, 20),
     (0, 1, 4, 5, 9, 10, 12, 15, 18, 21),
     (0, 1, 3, 6, 7, 11, 14, 15, 17, 21),
     (0, 1, 3, 5, 8, 12, 14, 15, 16, 21),
     (0, 1, 3, 5, 8, 11, 13, 15, 18, 21),
     (0, 2, 3, 4, 8, 12, 13, 15, 18, 20),
     (0, 1, 2, 7, 8, 11, 12, 16, 18, 20),
     (0, 1, 3, 5, 8, 12, 14, 15, 17, 20),
     (0, 1, 2, 7, 9, 11, 12, 15, 18, 20),
     (0, 1, 2, 6, 9, 10, 13, 16, 18, 20),
     (0, 1, 2, 6, 8, 11, 13, 16, 17, 21),
     (0, 1, 2, 6, 8, 11, 14, 16, 18, 19),
     (0, 1, 3, 6, 7, 11, 15, 16, 17, 19),
     (0, 2, 3, 5, 7, 12, 13, 16, 17, 20),
     (0, 2, 3, 4, 9, 11, 13, 16, 17, 20),
     (0, 1, 2, 6, 9, 11, 13, 15, 18, 20),
     (0, 1, 4, 5, 7, 12, 13, 16, 17, 20),
     (0, 1, 2, 7, 9, 10, 13, 16, 18, 19),
     (0, 1, 3, 7, 9, 10, 11, 16, 18, 20),
     (0, 1, 2, 6, 9, 10, 14, 16, 18, 19),
     (0, 2, 3, 6, 7, 11, 12, 17, 18, 19),
     (0, 2, 3, 5, 7, 11, 14, 15, 18, 20),
     (0, 1, 3, 7, 8, 10, 14, 15, 18, 19),
     (0, 2, 3, 5, 9, 11, 13, 15, 17, 20),
     (0, 1, 4, 6, 7, 11, 14, 15, 17, 20)]
])

def verify():
    assert len(A0)==3 and len(A1)==12
    for (t,cols),rows,expected in zip(tests(),ROWS,[31240,39270,49302,12963,14538],strict=True):
        assert all(sum(x)==t and tuple(sorted(set(x)))==x and 0<=x[0] and x[-1]<=35 for x in rows)
        assert len(cols)==len(rows)
        M=[local(x,cols) for x in rows]
        v=det_mod(M)
        print('Ten-electron degree',t,'matrix',len(M),'det mod',P,v,flush=True)
        assert v==expected
    cols=[tuple(range(6))+(i,) for i in range(6,9)]
    assert all(sum(x)==39 and tuple(sorted(set(x)))==x for x in ROWS7)
    M=[row(x,cols,labels,reverse_order=True) for x in ROWS7]
    v=det_mod(M)
    print('Seven-electron degree 39 matrix',len(M),'det mod',P,v)
    assert v==40335
    print('All derivative pole minors passed.')

if __name__=='__main__':verify()
