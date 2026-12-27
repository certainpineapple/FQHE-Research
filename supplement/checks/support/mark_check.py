"""Independent tests of the two coefficient maps in marked_power.md.
No external modules. Finite ranks here only test the formulas.
"""
from itertools import combinations_with_replacement as multisets, product
from math import comb
from collections import defaultdict
from charged_check import multiply,zeros_form
P=65521
if not __debug__:
    raise SystemExit('Assertions must be enabled.')

def rank(rows):
    basis={}
    for row in rows:
        row={i:x%P for i,x in row.items() if x%P}
        while row:
            j=min(row)
            v=row[j]
            if j not in basis:
                u=pow(v,-1,P)
                basis[j]={i:x*u%P for i,x in row.items()}
                break
            for i,x in basis[j].items():
                w=(row.get(i,0)-v*x)%P
                if w:row[i]=w
                elif i in row:del row[i]
    return len(basis)

def multset(n,k):
    return multisets(range(n+1),k)

def mul_m(a,b):
    return tuple(sorted(a+b))

def wcols(D,p,d,mark=(),sub=False):
    # Outputs are columns indexed by a monomial in U and a position in W.
    M=(p+1)*D-2
    h=zeros_form(mark)
    for mon in multset(p*D-int(sub),d):
        for j in range(M+1):
            v=defaultdict(int)
            for a in range(D-len(mark)+1):
                for l,c in enumerate(h):
                    b=j+1-a-l
                    if int(sub)<=b<=p*D:
                        v[a,mul_m(mon,(b-int(sub),))]+=c*(p*(a+l)-b)
            yield v

def wtest():
    sizes=cases=0
    for p,D,d in [(2,2,0),(2,3,1),(2,4,2),(3,3,1),(7,3,1),(7,4,2)]:
        for sub in [False,True]:
            w=list(wcols(D,p,d,sub=sub))
            assert rank(w)==len(w)
            cases+=1
            sizes+=len(w)
    print('Full and U(0)=0 Wronskian columns',cases,sizes)
    cases=sizes=0
    for p,d in [(2,0),(3,0),(7,0),(2,1),(3,1),(2,2)]:
        for roots in [(0,), (0,1), (0,0), (1,1,1), (0,0,1), (0,1,1,1)]:
            if d==2 and set(roots)!={0}:continue
            if d and p==3 and len(roots)>2:continue
            D=(p+1)*(d+1)-1+len(roots)
            w=list(wcols(D,p,d,roots))
            missing=(len(roots)-len(set(roots)))*comb(p*D+d,d)
            assert rank(w)==len(w)-missing,(p,d,roots)
            cases+=1
            sizes+=len(w)
    print('Restricted Wronskian columns with specified multiplicities',cases,sizes)

def polprod(a,b):
    c=defaultdict(int)
    for i,v in a.items():
        for j,w in b.items():c[mul_m(i,j)]+=v*w
    return c

def power(n,p):
    cols=[{():1}]
    for _ in range(p):
        c=[defaultdict(int) for _ in range(len(cols)+n)]
        for i,a in enumerate(cols):
            for j in range(n+1):
                for m,v in a.items():c[i+j][mul_m(m,(j,))]+=v
        cols=c
    return cols

def full():
    s1=s2=0
    for D,p in [(2,2),(3,2),(3,3),(4,2),(4,3),(5,2),(2,7)]:
        coeff=power(D,p)
        for k in range(1,D):
            def rows():
                for m in multset(D*p,k):
                    q={():1}
                    for i in m:q=polprod(q,coeff[i])
                    for a in range(D+1):yield polprod(q,{(a,):1})
            a=(D+1)*comb(p*D+k,k)
            b=((p+1)*D-1)*comb(p*D+k-1,k-1)
            assert rank(rows())==a-b,(D,p,k)
            s1+=1
            s2+=a
    print('All linear-in-Y relations, cases and columns',s1,s2)

def direct():
    n=m=0
    for p,D,k,r in [(2,4,1,2),(3,6,1,3),(7,9,1,2),(2,8,2,3),(2,9,2,4),(3,9,2,2)]:
        assert D>=(p+1)*k+r-1
        coeff=power(D,p)
        def rows():
            for m in multset(p*D,k):
                v={():1}
                for i in m:v=polprod(v,coeff[i])
                for x in range(r):
                    tag={(D,):1} if x==r-1 else {(i,):x**i for i in range(D+1) if x or not i}
                    yield polprod(v,tag)
        count=comb(p*D+k,k)*r
        assert rank(rows())==count
        n+=1
        m+=count
    print('Marked powers without Wronskian reduction, cases and columns',n,m)

def jets():
    n=0
    for p in (2,3,7,11):
        c=p+1
        for d in range(21):
            for e in range(1,18):
                for b in range(d+2):
                    h=c*b
                    u=e+p-1+h+(e==1 and b==0)
                    assert u==p+1+max(e+h-2,0)
                    assert u<=e+p+h and u<=e+p-1+h+(e==1 and b==0)
                    if b:
                        assert p+1+max(e+h-c-2,0)<=e+h-1
                    if b<=d:assert u-(e-1)<=c*(d+1)
                    n+=1
    for k in range(1,350):
        m=12*k+8
        assert m-1-k>=8*k+3*k-1
    print('Local Taylor bounds and size checks',n,349)
    print('All checks passed.')

if __name__=='__main__':
    full()
    wtest()
    direct()
    jets()
