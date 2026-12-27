"""Certificates for joint_order.md.  Python 3.10+ without third-party imports."""
from pathlib import Path
from math import factorial,isqrt
import json,sys
import readout
P=65521
if not __debug__:raise SystemExit('Python assertions required.')

def basis(n,t):
    total=t-n*(n-1)
    labs=[(d,r) for d in range(-2,n+1) for r in range(3) if d+r>=0]
    cap=total-sum(d for d,r in labs[:n-1])
    labs=[(d,r) for d in range(-2,cap+1) for r in range(3) if d+r>=0]
    def go(start,k,v):
        if k==0:
            if v==0:yield ()
            return
        for i in range(start,len(labs)-k+1):
            if sum(d for d,r in labs[i:i+k])>v:break
            for rest in go(i+1,k-1,v-labs[i][0]):yield (labs[i],)+rest
    return list(go(0,n,total))

def rank(A):
    rows={}
    for v in A:readout.add(rows,v)
    return len(rows)

def oriented(g):
    return tuple((i-a,a) for a,c in enumerate(g) for i in range(c))

def check_tables(out):
    assert P==readout.P and all(P%i for i in range(2,isqrt(P)+1))
    assert [(a['n'],a['t']) for a in out]==[(8,56),(10,95)]
    for data in out:
        n,t,X,Y,K=(data[k] for k in ('n','t','rows','values','kernel'))
        ops=basis(n,t)
        d,r,ix={8:(41,40,[37,38]),10:(261,246,[230,231])}[n]
        assert len(ops)==d and len(X)==len(Y)==r and len(K)==d-r
        assert len(set(map(tuple,X)))==r
        assert all(len(x)==n and min(x)>=0 and sorted(set(x))==x and sum(x)==t for x in X)
        assert all(len(a)==d and all(type(w) is int for w in a) for a in Y+K)
        bound=factorial(n)**2*(2*n-2)**(2*n)
        assert max(abs(w) for a in Y for w in a)<=bound<2**127
        assert rank(Y)==r and rank(K)==d-r
        assert all(sum(u*v for u,v in zip(a,b))==0 for a in Y for b in K)
        assert [j for j,c in enumerate(ops) if all(e for _,e in c)]==ix
        assert all(k[i]==0 for k in K for i in ix)
        counts=[tuple(sum(e==j for _,e in ops[i]) for j in range(3)) for i in ix]
        q=n//2
        assert set(counts)=={(0,q,q),(0,q-1,q+1)}
        signs=[]
        for i,g in zip(ix,counts):
            col=oriented(g)
            assert tuple(sorted(col))==ops[i]
            signs.append((-1)**sum(b>c for j,b in enumerate(col) for c in col[j+1:]))
        print('n t | matrix rank kernel | columns (0-based) counts signs:',n,t,'|',d,r,d-r,'|',ix,counts,signs,flush=True)
        # The only change B -> A surviving in the two-column quotient
        # lowers the last order-two row to order one.
        assert sorted(ix)==ix
        assert sum(e==2 and (a,1) not in oriented((0,q-1,q+1)) and a+1>=0 for a,e in oriented((0,q-1,q+1)))==1
        print('B(0,q-1,q+1) -> A(0,q,q), oriented:',(-1)**q*2*q,flush=True)

def recompute(data,all_rows):
    n,t,X,Y=(data[k] for k in ('n','t','rows','values'))
    ops=basis(n,t)
    labels=sorted(set(e for c in ops for e in c))
    cols=[tuple(labels.index(e) for e in c) for c in ops]
    for j in range(len(Y) if all_rows else 1):
        assert readout.row(X[j],cols,labels)==Y[j],(n,j)
        if j%10==0:print('Python recurrence n, row (0-based):',n,j,flush=True)

def small():
    for g,h,rows,expected in [
        ((1,2,2),(1,1,3),[(0,1,2,5,8),(0,1,2,6,7)],[[22392,266256],[-87552,-911136]]),
        ((1,1,1),(1,0,2),[(0,1,2)],[[132,-408]])]:
        ops=[oriented(g),oriented(h)]
        labels=sorted(set(e for c in ops for e in c))
        cols=[tuple(sorted(labels.index(e) for e in c)) for c in ops]
        sig=[(-1)**sum(b>v for i,b in enumerate(c) for v in c[i+1:]) for c in ops]
        val=[[s*y for s,y in zip(sig,readout.row(x,cols,labels,True))] for x in rows]
        assert val==expected,(val,expected)
        print('Small oriented B coefficients:',rows,val)
        if len(val)==2:assert val[0][0]*val[1][1]-val[0][1]*val[1][0]==2909088000

if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('joint_tables.json').read_bytes())
    check_tables(data)
    small()
    for item in data:recompute(item,'--all' in sys.argv)
    print('Checks passed.')

