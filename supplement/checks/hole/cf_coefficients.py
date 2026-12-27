"""Exact pre-projection highest weight of the extra 3/7 single-hole multiplet.

Usage: python cf_coefficients.py 4
       python cf_coefficients.py 7 --csv m7.csv
Slots are zero-based, ordered by layer and then increasing orbital index.
Layers 0,1 are full. i<j are the two holes in layer 2 and p the particle in 3.
The unit-norm pre-projection coefficient is sign * sqrt(probability).
The physical electronic projection must still be applied. Standard library only.
"""
from fractions import Fraction as Q
from math import comb
from functools import lru_cache
import argparse,csv,sys
def terms(m):
    if not isinstance(m,int) or m<4:
        raise ValueError('m must be an integer >= 4')
    q=m+1
    # a(i)=binom(i,q-3); a(j)>0 only for the last four j.
    for j in range(q-3,q+1):
        b=q-j
        cj=comb(q,b)
        for i in range(j):
            p=i+j+3-q
            a=(-1)**(i+j+1)*(comb(j,q-3)-comb(i,q-3))
            assert 0<=p<=q+2 and a
            # binom(q,i)*binom(q,j)/binom(q+2,p), using at most constant many factors.
            value=Q(cj,(q+1)*(q+2))
            for w in range(i+1,p+1):value*=w
            if b==0:value/=q-i
            elif b>=2:
                for w in range(1,b):value*=q-i+w
            yield i,j,p,a,value
def normalized(m):
    values=list(terms(m))
    assert len(values)==4*m-2
    norm=sum(a*a*w for i,j,p,a,w in values)
    for i,j,p,a,w in values:
        yield i,j,p,a,w,1 if a>0 else -1,a*a*w/norm
def write(m,out):
    fields=['hole_i','hole_j','particle_p','raw_coefficient','orbital_factor_squared','sign','probability']
    writer=csv.writer(out,lineterminator='\n')
    writer.writerow(fields)
    writer.writerows(normalized(m))
if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('m',type=int)
    cli.add_argument('--csv',metavar='PATH',help='Create a new UTF-8 CSV file. Existing files are preserved.')
    args=cli.parse_args()
    if args.m<4:cli.error('m must be at least 4')
    if args.csv:
        with open(args.csv,'x',encoding='utf-8',newline='') as out:write(args.m,out)
    else:write(args.m,sys.stdout)
