"""Explicit coefficient minors for the three low-excess spaces.

Standalone. Only ordinary coefficient extraction, with two Vandermonde
permutations and one permutation of operator rows. No confluence, no LLL
projection on selected angular momenta, and no imported tables.
"""
from itertools import combinations
from functools import lru_cache
from math import prod
from pathlib import Path
import json,sys
P=65521
def vectors(n,low):
    d=[(a,r) for a in range(low,n) for r in range(3) if a+r>=0]
    ops=[t for t in d if t[0]<=d[n-1][0]+2]
    cost=[i*(i-1)+sum(t[0] for t in ops[:i]) for i in range(n+1)]
    labels=[[]for _ in range(3)]
    for I in combinations(range(len(ops)),n):
        e=sum(ops[i][0] for i in I)-(cost[n]-n*(n-1))
        if e<=2:labels[e].append(sum(1<<i for i in I))
    if n>=11:assert [len(z)for z in labels]==[3,12,42]
    @lru_cache(None)
    def choices(state,x):
        A,B,T=state
        out=[]
        for i,(d,r) in enumerate(ops):
            if T>>i&1:continue
            k=x-d
            if k<0:break
            if k<r or k>=2*n-1:continue
            val=prod(k-z for z in range(r))*(-1)**((T>>i).bit_count()%2)
            for a in range(max(0,k-n+1),min(n,k+1)):
                b=k-a
                if A>>a&1 or B>>b&1:continue
                u=A|(1<<a);v=B|(1<<b)
                t=T|(1<<i)
                out.append(((min(u,v),max(u,v),t),val*(-1)**(((A>>a).bit_count()+(B>>b).bit_count())%2)))
        return tuple(out)
    def propagate(row,x):
        out={}
        for state,w in row.items():
            for b,y in choices(state,x):
                out[b]=out.get(b,0)+w*y
        return {b:y%P for b,y in out.items() if y%P}
    def extract(b):
        assert len(b)==n
        w={(0,0,0):1}
        for x in b:w=propagate(w,x)
        f=(1<<n)-1
        e=sum(b)-cost[n]
        assert e in range(3) and set(t for a,c,t in w)<=set(labels[e])
        return [w.get((f,f,i),0)for i in labels[e]]
    return cost,extract,propagate
def det(M):
    A=[x.copy()for x in M]
    assert len(A)==len(A[0])
    out=1
    for i in range(len(A)):
        k=next((k for k in range(i,len(A))if A[k][i]),None)
        if k is None:return 0
        if i!=k:out=-out;A[k],A[i]=A[i],A[k]
        out=out*A[i][i]%P
        inv=pow(A[i][i],-1,P)
        for j in range(i+1,len(A)):
            h=A[j][i]*inv%P
            A[j]=[(a-h*b)%P for a,b in zip(A[j],A[i])]
    return out%P
def independent(row,Q):
    v=row.copy()
    while v:
        pos=min(v)
        if pos not in Q:
            inv=pow(v[pos],-1,P)
            Q[pos]={k:a*inv%P for k,a in v.items()}
            return True
        c=v[pos]
        for k,a in Q[pos].items():
            t=(v.get(k,0)-c*a)%P
            if t:v[k]=t
            elif k in v:del v[k]
    return False
def select(n,low):
    cost,extract,propagate=vectors(n,low)
    R=[((),{(0,0,0):1})]
    for i in range(1,n+1):
        new=[]
        for e in range(4 if i<n else 3):
            Q={}
            for b,row in R:
                x=cost[i]+e-sum(b)
                if x<0 or x in b:continue
                z=propagate(row,x)
                if independent(z,Q):new.append((b+(x,),z))
        R=new
    return [sorted(b) for b,v in R]
def main():
    file=Path(__file__).with_name('prefix_rows.json')
    if '--choose' in sys.argv:
        data=[(n,low,select(n,low)) for n,low in [(11,-2),(14,-2),(11,0)]]
        with file.open('x',encoding='utf8')as out:json.dump(data,out,indent=None)
    _,six,_=vectors(6,-2)
    c=six((0,1,2,5,8,10))
    assert c==[407952%P]
    print('Initial six-particle coefficient mod',P,c)
    data=json.loads(file.read_text('utf8'))
    assert [(k,b) for k,b,_ in data]==[(11,-2),(14,-2),(11,0)]
    expected={(11,-2):(35093,38647,49723),(14,-2):(53375,9205,56762),
              (11,0):(41853,43479,29983)}
    for n,low,rows in data:
        cost,extract,_=vectors(n,low)
        for e,l in enumerate([3,12,42]):
            B=[b for b in rows if sum(b)==cost[-1]+e]
            assert len(B)==l,(n,low,e,len(B),l)
            assert all(sorted(set(b))==b and b[0]>=0 for b in B)
            M=[extract(b) for b in B]
            d=det(M)
            print('n, low, e, size, determinant:',n,low,e,len(B),d,flush=True)
            assert d==expected[n,low][e] and d
    print('All nine minor checks passed.')
if __name__=='__main__':main()