"""Multiplicity counts of the bosonic B_{k,t}, using the symmetric power.

Each irreducible copy carrying degree t contributes one weight vector.
Ranks and the flux cut are calculated over Q. Two separate enumerations
of the weight multiplicities check the combinatorial convention.
"""
from functools import cache
from jets import s, image, block, stack

def bosons(k,t,F):
    assert min(k,t,F)>=0
    a=[[0]*(t+1) for r in range(k+1)]
    a[0][0]=1
    for i in range(F+1):
        for r in range(1,k+1):
            for v in range(i,t+1):
                a[r][v]+=a[r-1][v-i]
    return a[k][t]

@cache
def rectangle(k,t,F):
    if t==0:return 1
    if k<=0 or F<=0 or t<0 or t>k*F:return 0
    return rectangle(k,t,F-1)+rectangle(k-1,t-F,F)

def counts(k,t,fluxes):
    e=t-s(k)
    assert e>=0
    R=image(k,0,e)
    out=[]
    for F in fluxes:
        assert 2*t<=k*F
        total=bosons(k,t,F)
        assert total==rectangle(k,t,F)==rectangle(F,t,k)
        rows=[block(k,0,e,1,b) for b in range(t-F-s(k-1))]
        if rows:
            M=stack(*rows)
            assert stack(M,R).rank()==R.nrows()
            excess=M.rank()
        else:
            excess=0
        keep=R.nrows()-excess
        assert 0<=keep<=total
        print('B',k,t,'F',F,'weight',total,'image',R.nrows(),'over',excess,
              'allowed',keep,'excluded',total-keep,flush=True)
        out.append((total,keep,total-keep))
    return out

if __name__=='__main__':
    assert counts(9,36,[8,12,16])[0][1]==1
    counts(9,39,[12,16])
    counts(10,48,[12,16,20])
    print('Symmetric power counts passed.')
