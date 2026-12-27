"""Ordered monomial checks at the two endpoint sizes, using left-ordered rows.

This module uses neither the cut matrices nor the residue equations.
"""
from functools import cache
from pathlib import Path
import json
from flint import fmpz_mat
from nine import parts,mult

rows9=[(0, 0, 0, 2, 4, 5, 7, 8, 10),
    (0, 0, 0, 2, 4, 6, 6, 8, 10),
    (0, 0, 0, 2, 4, 5, 7, 9, 9),
    (0, 0, 0, 2, 4, 6, 7, 7, 10),
    (0, 0, 0, 2, 4, 6, 6, 9, 9),
    (0, 0, 0, 2, 4, 5, 8, 8, 9),
    (0, 0, 0, 2, 4, 6, 7, 8, 9),
    (0, 0, 0, 3, 3, 6, 7, 8, 9)]
rows10=[(0, 0, 0, 2, 4, 5, 7, 8, 10, 12),
    (0, 0, 0, 2, 4, 6, 6, 8, 10, 12),
    (0, 0, 0, 2, 4, 5, 7, 9, 9, 12),
    (0, 0, 0, 2, 4, 5, 7, 8, 11, 11),
    (0, 0, 0, 2, 4, 6, 7, 7, 10, 12),
    (0, 0, 0, 2, 4, 6, 6, 9, 9, 12),
    (0, 0, 0, 2, 4, 6, 6, 8, 11, 11),
    (0, 0, 0, 2, 4, 5, 8, 8, 9, 12),
    (0, 0, 0, 2, 4, 6, 7, 7, 11, 11),
    (0, 0, 0, 2, 4, 5, 7, 9, 10, 11),
    (0, 0, 0, 2, 4, 6, 7, 8, 9, 12),
    (0, 0, 0, 2, 4, 6, 6, 9, 10, 11),
    (0, 0, 0, 2, 4, 5, 8, 8, 10, 11),
    (0, 0, 0, 3, 3, 6, 7, 8, 9, 12),
    (0, 0, 0, 2, 5, 5, 6, 9, 10, 11),
    (0, 0, 0, 2, 4, 6, 8, 8, 8, 12),
    (0, 0, 0, 2, 4, 5, 8, 9, 9, 11),
    (0, 0, 0, 2, 4, 6, 7, 8, 10, 11),
    (0, 0, 0, 3, 3, 6, 7, 8, 10, 11),
    (0, 0, 0, 2, 5, 5, 7, 8, 10, 11),
    (0, 0, 0, 2, 4, 7, 7, 7, 10, 11),
    (0, 0, 0, 2, 4, 6, 7, 9, 9, 11),
    (0, 0, 0, 3, 3, 6, 7, 9, 9, 11),
    (0, 0, 0, 2, 5, 5, 7, 9, 9, 11),
    (0, 0, 0, 2, 4, 6, 8, 8, 9, 11),
    (0, 0, 0, 3, 3, 6, 8, 8, 9, 11),
    (0, 0, 0, 2, 5, 6, 7, 8, 9, 11)]

def determinants(n,total):
    # possible d are -2,..,maxd, ordered by d and then r
    required=total-n*(n-1)//2
    minimum=sorted([a-r for a in range(n) for r in range(3)])
    maxd=required-sum(minimum[:n-1])
    options=[(d,r) for d in range(-2,maxd+1) for r in range(3) if d>=-r]
    def walk(S,i,t):
        k=n-len(S)
        if not k:
            if not t:
                yield S
            return
        for j in range(i,len(options)-k+1):
            if sum(x for x,r in options[j:j+k])>t:
                break
            yield from walk(S+(options[j],),j+1,t-options[j][0])
    return list(walk((),0,required))

def column(S,rows):
    n=len(S)
    @cache
    def process(B,p):
        if not p:
            return 1
        d,r=S[n-len(B)]
        v=0
        for i,b in enumerate(B):
            x=b+d
            if x in p and b>=r:
                u=p.index(x)
                w=(1,b,b*(b-1))[r]
                v+=(-1)**i*w*process(B[:i]+B[i+1:],p[:u]+p[u+1:])
        return v
    col=[mult(p)*process(tuple(range(n)),p) for p in rows]
    process.cache_clear()
    return col

def main():
    L=determinants(9,36)
    assert len(L)==9 and all(len(p)==9 and sum(p)==36 and p[-1]>8 for p in rows9)
    A=fmpz_mat([column(S,rows9) for S in L])
    assert A.rank()==8
    print('N=9 F=8: 9 formal columns, rank on 8 forbidden monomials',A.rank(),flush=True)
    f=json.loads(Path(__file__).with_name('nine_data.json').read_text(encoding='utf8'))['f']
    coeff=dict(zip(parts(12,72),f,strict=True))
    L=determinants(10,48)
    assert len(L)==42 and all(len(p)==10 and sum(p)==48 and p[-1]<=12 for p in rows10)
    V=[column(S,rows10) for S in L]
    extra=[coeff[p+(12,12)] for p in rows10]
    r=fmpz_mat(V).rank()
    b=fmpz_mat(V+[extra]).rank()
    assert (r,b)==(26,27)
    print('N=12 F=12: 42 formal columns on 27 rows, rank',r,'with f',b,flush=True)
    print('Both endpoint checks passed.')

if __name__=='__main__':
    main()
