"""Exact contact pencil at 12 particles and zero excess degree.
The three entries on each column are measurements X,Y,C. Each row uses
one assignment of the six spectator coordinates, with the first cluster at 0.
The calculation uses rational arithmetic only. Python >=3.10.
"""
from math import prod
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
def vand(z):return prod(b-a for a,b in combinations(z,2))
def evaluate(num,ratio,z,t):
    # compact U^(12-num) and V^num with V_g=-ratio*g'+delta*g*partial
    bsize=6
    @lru_cache(None)
    def rotated(g,B,left):
        if not left:return Q(1)
        i=left[0]
        w=Q(6-g*ratio,z[i])+sum(Q(1-(ratio if j in B else 0),z[i]-z[j])for j in range(bsize)if i!=j)
        return w*rotated(g,B,left[1:])+(ratio**2+t-3)*sum(rotated(g,B,left[1:r]+left[r+1:])/((z[i]-z[j])**2)for r,j in enumerate(left)if r)
    out=[Q(0)]*3
    for g,vec in [(3,(0,8*t,-8)),(4,(-8*t*t,12*t*t+8*t+24*(ratio-2)*t,-12*(t+2*ratio-4)))]:
        for B in combinations(range(6),num-g):
            A=tuple(i for i in range(6) if i not in B)
            sign=(-1)**(sum(a>b for a in A for b in B)+g*len(A))
            f=sign*vand([z[i] for i in A])*vand([z[i] for i in B])*prod(z[i]**(6-g)for i in A)*prod(z[i]**g for i in B)
            w=f*rotated(g,B,B)
            for i in range(3):out[i]+=w*vec[i]
    return out
def interpolate(num,ratio,z):
    rows=[evaluate(num,ratio,z,t)for t in range(5)]
    for t,row in enumerate(rows):assert row[0]+t*row[1]+t*t*row[2]==0
    f=rows[0]
    b=[(v+w)/2-u for u,v,w in zip(f,rows[1],evaluate(num,ratio,z,-1))]
    c=[(v-2*w+u-2*r)/6 for u,v,w,r in zip(f,rows[2],rows[1],b)]
    a=[v-u-r-s for v,u,r,s in zip(rows[1],f,b,c)]
    for t,row in enumerate(rows):
        assert row==[u+t*(v+t*(w+t*z))for u,v,w,z in zip(f,a,b,c)]
    return f,a,b,c
def rank(m):
    p={}
    for v in m:
        v=list(map(Q,v))
        for k in range(len(v)):
            if not v[k]:continue
            if k not in p:p[k]=[x/v[k]for x in v];break
            v=[x-v[k]*y for x,y in zip(v,p[k])]
    return len(p)
def check():
    rows=[]
    data=[]
    points=[(1,2,3,4,5,r) for r in (6,7,9,11,18,24,45)]
    points.extend([(1,3,7,9,10,14),(1,2,5,6,7,8),(3,5,8,10,21,24),(2,6,8,10,12,17),(1,2,5,8,10,14),(1,2,8,10,12,44),(1,4,5,10,14,16)])
    for z in points:
        y=interpolate(7,Q(11,6),z)
        w=interpolate(6,Q(2),z)
        assert y[1]==[-3*x for x in y[0]]
        a,b,c,d,e,f=y[0][2],y[3][0],y[2][2],w[2][0],w[1][2],w[3][0]
        if not rows:ratio=w[0][2]/a;print('O0/Y0',ratio)
        assert w[0][2]==ratio*a
        assert y==([0,0,a],[0,0,-3*a],[-a,3*a-b,c],[b,-c,0])
        assert w==([0,0,a*ratio],[0,-d-ratio*a,e],[d,-f-e,3*f/2],[f,-3*f/2,0])
        if rank(rows+[[a,b,c,d,e,f]])>len(rows):
            rows.append([a,b,c,d,e,f])
            data.append(z)
    print('rank',rank(rows))
    print('points',data)
    for z,row in zip(data,rows):
        print(z,' '.join(str(x)for x in row))
    assert rank(rows)==6 and ratio==1
    from itertools import permutations
    prime=1000003
    assert all(x.denominator%prime for row in rows for x in row)
    vals=[[x.numerator*pow(x.denominator,-1,prime)%prime for x in row]for row in rows]
    det=sum((-1)**sum(x>y for x,y in combinations(perm,2))*prod(row[i]for row,i in zip(vals,perm))for perm in permutations(range(6)))%prime
    assert det
    print('mod',prime,'det',det)
    print('tex',r'\begin{pmatrix}'+r'\\'.join('&'.join(map(str,row))for row in vals)+r'\end{pmatrix}')
if __name__=='__main__':check()
