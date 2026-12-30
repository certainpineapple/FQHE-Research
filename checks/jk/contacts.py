"""Exact JK contacts at 3/7 and 4/9. Modular tests give rank lower bounds and nonvanishing."""
from itertools import combinations, permutations, product
from collections import Counter
from math import prod, comb, factorial
from fractions import Fraction
from functools import cache
import random
import sympy as sp
assert __debug__
p=65521
def detmod(A,prime=p):
    A=[r[:] for r in A]
    d=1
    for i in range(len(A)):
        j=next((j for j in range(i,len(A)) if A[j][i]%prime),None)
        if j is None:return 0
        if i!=j:A[j],A[i]=A[i],A[j];d=-d
        r=A[i];d=d*r[i]%prime; inv=pow(r[i],-1,prime)
        for q in A[i+1:]:
            x=q[i]*inv%prime
            if x:
                for k in range(i+1,len(r)):q[k]=(q[k]-x*r[k])%prime
    return d
def reduce_mod(A):
    A=[list(r) for r in A]
    n=0; piv=[]
    for i in range(len(A[0])):
        j=next((j for j in range(n,len(A)) if A[j][i]%p),None)
        if j is None:continue
        A[j],A[n]=A[n],A[j]
        s=pow(A[n][i],-1,p)
        A[n]=[x*s%p for x in A[n]]
        for j,r in enumerate(A):
            if j!=n and r[i]%p:
                A[j]=[(x-r[i]*y)%p for x,y in zip(r,A[n])]
        piv.append(i);n+=1
        if n==len(A):break
    return A,piv

# All possible label lists, generated directly from shifts, no color ansatz.
def labelsets(k,l,shift):
    start=sorted((j-t,t) for t in range(l+1) for j in range(k))
    labels=sorted((j-t,t) for t in range(l+1)
                  for j in range(shift-sum(h for h,t in start[:k-1])+t+1))
    def search(v,i,n,b):
        if not n:
            if b==0:yield v
            return
        while i+n<=len(labels) and sum(h for h,t in labels[i:i+n])<=b:
            yield from search(v+[labels[i]],i+1,n-1,b-labels[i][0]);i+=1
    return list(search([],0,k,shift))

def entries(roots,sets):
    # At each distinct x, multiply (x-y)+u for all other roots.
    # Its t-th Taylor coefficient represents f^(t+1)(x)/(t+1)!.
    C={}
    for h,t in set(sum(sets,[])):
        C[h,t]=[]
        for x in roots:
            a=[1]+[0]*t
            for z in roots:
                if z!=x:
                    a=[((x-z)*v+(a[j-1] if j else 0))%p for j,v in enumerate(a)]
            C[h,t].append(pow(x,h+t,p)*a[t]%p)
    return C
def slices(roots,sets):
    C=entries(roots,sets)
    v=prod(x-y for y,x in combinations(roots,2))%p
    iv=pow(v,-1,p)
    return [iv*detmod([C[c] for c in T])%p for T in sets]

def measure93():
    # Evaluate at distinct roots and interpolate in the last particle.
    # Degree <= k-1+max(h), by the electronic Jastrow bound and division by Delta.
    sets=labelsets(10,2,3)
    assert len(sets)==42
    cap=9+max(h for t in sets for h,j in t)
    mat=[]; test=[]; pts=[]
    for i in range(40):
        r=109+397*i; X=[]
        for j in range(9):
            r=16807*r%2147483647; X.append(r%p)
        assert len(set(X))==9
        pts.append(X)
        Y=[y for y in range(100) if y not in X][:cap+1]
        V=[[pow(y,j,p) for y in Y]+[int(j==8)] for j in range(cap+1)]
        W=[r[-1] for r in reduce_mod(V)[0]]
        rows=[slices(X+[y],sets) for y in Y]
        mat.append([sum(a*b for a,b in zip(W,c))%p for c in zip(*rows)])
        @cache
        def match(x,b):
            if b==0:return 1
            if len(x)<2*b:return 0
            return (match(x[1:],b)+sum(pow(x[j]-x[0],12,p)*match(x[1:j]+x[j+1:],b-1)
                for j in range(1,len(x))))%p
        test.append(sum(comb(12,8)*a**4*match(tuple(X[:j]+X[j+1:]),3) for j,a in enumerate(X))%p)
    A,piv=reduce_mod([list(row) for row in zip(*mat)])
    assert piv==list(range(39))
    assert detmod([r[:39] for r in mat[:39]])
    lam=[-row[-1] for row in A[:39]]+[1]
    value=sum(a*b for a,b in zip(lam,test))%p
    print('ten roots, cap',cap,'rank mod 65521',len(piv),'matching value',value)
    assert value==8328
    return pts,lam
points,lam=measure93()

def saturation():
    rng=random.Random(19)
    for k,l,sh in ((9,2,0),(20,3,10)):
        sets=labelsets(k,l,sh)
        dim=len(sets)
        assert dim=={9:9,20:140}[k]
        # Use distinct roots (different from the author's coefficient samples).
        # Reuse common columns by a change of basis from the first nonsingular block.
        common=sorted(set.intersection(*(set(t) for t in sets)))
        n=len(common)
        A=[]
        for _ in range(dim):
            X=rng.sample(range(1,p),k);C=entries(X,sets)
            head,piv=reduce_mod([C[c] for c in common])
            assert len(piv)==n
            free=[i for i in range(k) if i not in piv]
            row={}
            for key,v in C.items():
                if key not in common:
                    row[key]=[(v[i]-sum(v[t]*h[i] for t,h in zip(piv,head)))%p for i in free]
            A.append([detmod([row[c] for c in T if c in row]) for T in sets])
        # Common column order followed by the other columns changes only fixed column signs.
        val=detmod(A)
        print('JK p=2, k, independent columns, scaled det mod 65521',k,dim,val)
        assert val
saturation()

def templates():
    # Count marked templates using generating functions of the allowed ordinary labels.
    for k,T in [(5,5),(6,12),(7,21),(8,32),(9,45)]:
        c=[]
        for h in [1,2]:
            total=fixed=0
            for mask in product([0,1], repeat=2*h):
                m=k-h-sum(mask)
                if m<0:continue
                L=T-comb(k,2)-9*comb(h,2)+sum(u*(1+i%2) for i,u in enumerate(mask))
                cnt=Counter({(0,0):1})
                for j in [-1]+[j for j in range(L+2) for _ in (0,1)]:
                    cnt.update({(n+1,w+j):v for (n,w),v in cnt.items() if n<m and w+j<=L})
                total+=sum(v*comb(L-w+h,h) for (n,w),v in cnt.items() if n==m and w<=L)
                if h==2 and mask[:2]==mask[2:]:
                    fixed+=sum(v*((L-w)//2+1) for (n,w),v in cnt.items() if n==m and w<=L)
            if h==2:print('ordered, fixed under exchange',k,total,fixed)
            c.append(total if h==1 else (total+fixed)//2)
        print('k and numbers of templates (enumeration only)',k,c)
        assert c=={5:[0,0],6:[6,0],7:[67,0],8:[543,28],9:[3810,1408]}[k]
templates()
# Exact, labeled six-particle coefficients. Each of two oriented linear factors
# per edge can donate its power to either end. Current powers are "own" and
# "other" (or A,B on the crossed graph); they are kept separate for JK.
@cache
def pay(state,slots):
    # A request from an earlier i either ends at the present j or somewhere later.
    ways=Counter()
    for mask in product([0,1],repeat=len(state)):
        if all(0<=d-v<=slots for d,v in zip(state,mask)):
            t=tuple(sorted(d-v for d,v in zip(state,mask) if d!=v))
            ways[sum(mask),t]+=1
    return tuple((a,s,w) for (a,s),w in ways.items())

def six(alpha,mode,weights=None):
    l=3 if mode=='cross' else 2
    T=tuple((h,t) for h in range(-l,3-l) for t in range(-h,l+1))
    @cache
    def rec(i,cols,left,right):
        if i==6:return int(not (left or right))
        tot=0
        for j,(h,t) in enumerate(cols):
            if j and h==cols[j-1][0]:continue
            group=tuple(u for u in cols if u[0]==h)
            # Enumerate this shift once, antisymmetrize its different derivative orders.
            for a,A,w1 in pay(left,5-i):
                for b,B,w2 in pay(right,5-i):
                    s=alpha[i]-h-2*i+a+b
                    for r in range(max(0,s-5+i),min(5-i,s)+1):
                        e=s-r
                        own=i-b+r; other=i-a+e
                        nxt=tuple(sorted(A+((r,) if r else ())))
                        ny=tuple(sorted(B+((e,) if e else ())))
                        for z,(_,t) in enumerate(group,j):
                            if mode=='J':value=comb(own,t)
                            elif mode=='D':value=comb(own+other,t)*factorial(t)
                            else:value=weights[own,other,t]
                            if value:
                                tot+=(-1)**(z+s)*w1*w2*value*rec(i+1,cols[:z]+cols[z+1:],nxt,ny)
        return tot
    return rec(0,T,(),())

def gram():
    pairs={A:(six(A,'D'),six(A,'J')) for A in combinations(range(11),6) if sum(A)==26}
    A=(0,1,2,5,8,10);B=(0,1,2,6,7,10)
    print('literal Eq UD, ordered labels, D without 1/t!, J with:',pairs[A],pairs[B])
    g=[[sum(v[r]*v[s]*prod(factorial(i) for i in u) for u,v in pairs.items()) for r in range(2)] for s in range(2)]
    print('nonzero counts',*[sum(v[i]!=0 for v in pairs.values()) for i in range(2)])
    assert all(x%505658474496000==0 for z in g for x in z)
    print('Gram divided by 505658474496000:',[[x//505658474496000 for x in z] for z in g])
    sin2=1-Fraction(g[0][1]**2,g[0][0]*g[1][1])
    assert sin2==Fraction(4718030904955,3875516210221076)
    print('limit sin^2',sin2)
gram()

def nonagon():
    def cases(k):
        for a in product(range(k+1),repeat=4):
            if sum(a)>k:continue
            A=a+(k-sum(a),)
            yield comb(k,2)+sum(comb(v,2) for v in A)-min(A[0:2])-min(A[2:4]), A
    degs=[min(cases(k))[0] for k in range(5,10)]
    assert degs==[8,14,20,28,36] and [t for e,t in cases(9) if e==36]==[(2,2,2,2,1)]
    # Vandermonde changes by the permutation sign. Divide out the four missing edges.
    roots=[pow(16,i,109) for i in range(9)]
    assert len(set(roots))==9 and pow(16,9,109)==1
    delta=prod(y-x for x,y in combinations(roots,2))%109
    def terms(order):
        sign=(-1)**sum(i>j for i,j in combinations(order,2))
        a,b,c,d,e,f,g,h=[roots[j] for j in order]
        return sign*(b-a)*(d-c)*(f-e)*(h-g)*pow((c-a)*(d-b)*(g-e)*(h-f),-1,109)
    v=9*delta*sum(terms(u) for u in permutations(range(8)))%109
    print('contact minima, nonagon value',degs,v)
    assert v==76
nonagon()
def bareiss(M):
    a=[row[:] for row in M]
    old=1; sign=1
    for j in range(len(a)-1):
        if not a[j][j]:
            t=next((i for i in range(j+1,len(a)) if a[i][j]),None)
            if t is None:return 0
            a[j],a[t]=a[t],a[j];sign=-sign
        v=a[j];c=v[j]
        for i in range(j+1,len(a)):
            r=a[i];d=r[j]
            for h in range(j+1,len(a)):r[h]=(r[h]*c-v[h]*d)//old
        old=c
    return sign*a[-1][-1]

def rankQQ(points):
    sets=labelsets(10,2,3)
    def at(xs):
        v=prod(y-x for x,y in combinations(xs,2))
        E=[]
        for x in xs:
            a=b=0;c=1
            for y in xs:
                if x!=y:
                    a,b,c=a*(x-y)+b,b*(x-y)+c,c*(x-y)
            E.append((c,b,a))
        rows={(h,t):[x**(h+t)*e[t] for x,e in zip(xs,E)] for h,t in set(sum(sets,[]))}
        return [bareiss([rows[u] for u in T])//v for T in sets]
    # Integer forward differences give [x^8] of the 13th-degree polynomial.
    Y=list(range(14)); weights=[]
    for i in Y:
        a=[1]+[0]*8
        for j in Y:
            if j!=i:a=[-j*v+(a[h-1] if h else 0) for h,v in enumerate(a)]
        weights.append((-1)**(13-i)*comb(13,i)*a[8])
    assert all(sum(w*t**j for w,t in zip(weights,Y))==factorial(13)*(j==8) for j in Y)
    A=[]
    for X in points:
        assert not set(X).intersection(Y)
        A.append([sum(u*v for u,v in zip(weights,col)) for col in zip(*(at(X+[y]) for y in Y))])
    assert detmod([row[:39] for row in A[:39]])
    certify=[bareiss([row[:39]+[row[j]] for row in A]) for j in range(39,42)]
    assert certify==[0,0,0]
    print('exact rank of evaluation matrix = 39. Three bordered integer determinants',certify)

rankQQ(points)
