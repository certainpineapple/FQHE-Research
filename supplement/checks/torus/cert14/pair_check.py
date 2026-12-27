"""Independent integer-operator check: use a 512-dimensional Fock space, then
restrict the commutator to allowed occupations and do rational LDL^T.
Uses only the Python standard library. No SDP solver.
"""
import json
from math import factorial,comb,prod
from pathlib import Path
from fractions import Fraction as Q
from collections import defaultdict
if not __debug__:raise RuntimeError("Assertions required")
want={('J','p1',1):'1/28',('J','p1',-1):'-1/4',
      ('B','p1',1):'1/28',('B','p1',-1):'-7/40',
      ('B','short',-1):'-13/80',('B','spread',1):'1/80'}
def occ(i):
    return [j for j in range(9)if (i>>j)&1]
def mask(x):
    return sum(1<<j for j in x)
def keep(i,mode):
    d=occ(i)
    for j in range(len(d)):
        # Index increments in increasing order, including the electronic difference.
        increments=([0,1,4,7,8,11,14,15,18] if mode=='B'else [0,1,2,5,8,10,13,15,17])
        if sum(d[:j+1])<sum(increments[:j+1]):return False
    return True
def moment(i,key):
    if not i&1:return Q()
    t=lambda a:Q((i>>a)&1)
    if key=='p1':return t(1)
    if key=='short':return sum((7-j)*t(j)for j in range(1,7))/21
    assert key=='spread'
    p={}
    for m in range(1,8,2):
        p[m]=2**(m-1)*t(m)-sum(comb(m,k)*v for k,v in p.items())
    return (5*p[5]+2*p[7])/7-p[1]
def ldl(A):
    n=len(A)
    for k in range(n):
        assert A[k][k]>0
        for i in range(k+1,n):
            b=Q(A[i][k],A[k][k])
            for j in range(k+1,n): A[i][j]-=b*A[k][j]
def check(item):
    mode,key,sign,v,m,den,a,b,rows=item
    assert v==want[mode,key,sign]and m==9 and type(den)==int and den>0
    assert type(a)==type(b)==int
    K=defaultdict(list)
    W=defaultdict(list)
    for i in range(512):
        for j in range(8):
            if (i>>j)&3==1:K[i].append((i+(1<<j),j+1))
    for x,y,c in rows:
        assert len(x)==len(y) and sum(x)==sum(y)+1
        assert occ(mask(x))==x and occ(mask(y))==y and mask(x)<256 and mask(y)<256
        assert type(c)==int
        W[mask(x)].append((mask(y),c))
        W[256+mask(x)].append((256+mask(y),factorial(8)*c))
    # D [O,A] D = (D O D) (D^-1 A D) - (D A D^-1)(D O D),
    # A = sum_j sqrt(j+1) c^dag_(j+1)c_j, D = diag sqrt(prod occupied factorials).
    M=defaultdict(int);B=defaultdict(list)
    for i in range(512):
        for t,k in K[i]:
            for j,v0 in W[t]:M[j,i]+=v0
        for t,v0 in W[i]:
            for j,k in K[t]:M[j,i]-=v0*k
        w=prod(factorial(j)for j in occ(i))
        h=den*(sign*moment(i,key)-Q(v))+a*(int(i&1)-Q(3,7))+b*((i>>8)-Q(3,7))
        assert h.denominator==1
        M[i,i]+=int(h)*w
        if keep(i,mode):B[i.bit_count(),sum(occ(i))].append(i)
    assert all(sum(occ(i))==sum(occ(j))and i.bit_count()==j.bit_count()for i,j in M)
    for g in B.values():
        ldl([[M[i,j]+M[j,i]for j in g]for i in g])
    print('rational LDL',mode,key,sign,v,'blocks',len(B),'states',sum(map(len,B.values())))
if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('pair_dual.json').read_text('ascii'))
    assert len(data)==len(want)and {tuple(d[:3])for d in data}==set(want)
    for item in data:check(item)
    print('SECOND INTEGER WINDOW PASS')

