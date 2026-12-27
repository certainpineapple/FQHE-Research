"""Independent small coefficient maps for two_slots, apolar_cut and central_groups.
Default needs only standard Python. --extended uses NumPy and python-flint.
"""
from collections import defaultdict
from math import comb,prod
from fractions import Fraction as Q
from random import Random
from itertools import combinations_with_replacement as mult,product
from functools import cache
import sys
from mark_check import rank
from readout import P
from direct_check import triples
if not __debug__:raise SystemExit('Keep Python assertions enabled.')

def product2(u,v):
    # row monomials use G powers 1,...,k, then the t power,
    # and finally f powers 1,...,a. All leading coefficients restored by degree.
    w=defaultdict(int)
    for x,c in u.items():
        for y,b in v.items():
            z=tuple(i+j for i,j in zip(x,y))
            w[z]+=c*b
    return {m:c%P for m,c in w.items() if c%P}

def power(A,n):
    k=len(next(iter(A[0])))
    rows=[{(0,)*k:1}]
    for _ in range(n):
        B=[defaultdict(int) for _ in range(len(rows)+len(A)-1)]
        for i,u in enumerate(rows):
            for j,v in enumerate(A):
                for x,c in product2(u,v).items():B[i+j][x]+=c
        rows=B
    return rows

def merge(A,B):
    C=[defaultdict(int) for _ in range(len(A)+len(B)-1)]
    for i,u in enumerate(A):
        for j,v in enumerate(B):
            for x,c in product2(u,v).items():C[i+j][x]+=c
    return C

def check_product(k,a,d,big=False):
    n=7*d
    p=k+1+a
    one={(0,)*p:1}
    def unit(i,sign=1):
        return {tuple(int(l==i) for l in range(p)):sign}
    G=[one]+[unit(i) for i in range(k)]
    L=[one,unit(k,-1)]
    F=[one]+[unit(k+i) for i in range(1,a+1)]
    T=merge(power(G,7),L)
    B=merge(power(G,2),F)
    def family(rows,r):
        result=defaultdict(list)
        for inds in mult(range(len(rows)),r):
            val=one
            for j in inds:val=product2(val,rows[j])
            result[sum(inds)].append(val)
        return result
    Tpower=family(T,d)
    Bpair=family(B,2)
    # On the affine chart G(z)=z^k+g_1 z^(k-1)+..., F defined similarly.
    # F(t) is evaluated in this coordinate with no extra sign.
    eval_f={}
    for j,c in enumerate(F):
        y=(0,)*k+(a-j,)+(0,)*a
        eval_f.update(product2(c,{y:1}))
    eval2=product2(eval_f,eval_f)
    target=defaultdict(list)
    for gm in mult(range(k+1),n+4):
        cnt=tuple(gm.count(j+1) for j in range(k))
        for t in range(d-2*a+1):
            r=product2(eval2,{cnt+(t,)+(0,)*a:1})
            target[sum(gm)+t+2*a].append(r)
    if big:
        import numpy as np
        import flint
    number=total=tests=0
    # Optional large tests use one central weight together
    # with two noncentral weights. Regular tests cover every weight.
    weights=sorted(target) if not big else sorted({min(target)+3,max(target)//2,max(target)//3})
    for w in weights:
        source=[product2(v,z) for i,u in Bpair.items() for v in u for z in Tpower.get(w-i,())]
        if big:
            dst=target[w]
            columns=sorted(set().union(*(set(r) for r in source+dst)))
            indices={x:i for i,x in enumerate(columns)}
            S=np.zeros((len(source)+len(dst),len(columns)),dtype=np.int64)
            for l,y in enumerate(source+dst):
                for x,b in y.items():S[l,indices[x]]=int(b%P)
            def fast_rank(A):
                return flint.nmod_mat(A.tolist(),P).rank()
            full=fast_rank(S[:len(source)])
            assert fast_rank(S)==full
        else:
            full=rank(source)
            assert rank(source+target[w])==full,(k,a,d,w)
        number+=len(source);total+=full;tests+=len(target[w])
    print('B^2 T^d, k a d, weights, source columns, rank, target columns',k,a,d,len(weights),number,total,tests)

def one_chart():
    # Reconstruct H(t)^2 t^j as a polynomial in V_1,...,V_{2a+j}
    # from the derivative in the coordinates (V_1,...,V_a,t).
    rnd=Random(1333)
    g=Q(-2,7)
    def choose(t,j):return prod((t-i)/Q(i+1) for i in range(j))
    def val(a,t):return sum(b*t**i for i,b in enumerate(a))
    n=0
    for a in range(8):
        for repeat in range(3):
            t=Q(rnd.randint(1,100),rnd.randint(1,100))
            u=[Q(1)]+[Q(rnd.randint(-3,3)) for _ in range(a)]
            V=[sum(u[i]*(-t)**(j-i)*choose(g,j-i) for i in range(min(j,a)+1)) for j in range(2*a+8)]
            # H in coordinates V,t, low to high powers in the variable t
            H=[V[a-i]*sum((-1)**l*choose(-g,l) for l in range(i+1)) for i in range(a+1)]
            assert val(H,t)==sum(u[i]*t**(a-i) for i in range(a+1))
            for d in range(8):
                # (d/dt)(t^d H^2)/H=sum_i (d+2i) h_i t^(d+i-1)
                ans=Q(0)
                for i,y in enumerate(H):
                    if d+2*i==0:continue
                    b=d+i-1
                    V0=V[a+1+b]
                    ans+=(d+2*i)*y*V0/(-g*(-1)**b*choose(g-1,b))
                if d==0:ans+=H[0]**2
                assert ans==t**d*val(H,t)**2
                n+=1
    print('Single-chart inverse polynomial evaluations',n)

def compatible():
    n=0
    # Form the matrix of new, previously undetermined jet values in (7).
    for a in range(8):
        for r in range(16):
            def pairs(j):
                return {(x,y) for x in range(-j,a+1) for y in range(x,a+1)
                             if max(-x,0)+max(-y,0)<=j}
            old=pairs(r);new=pairs(r+1)-old
            M=[]
            for x,y in sorted(old):
                costs=defaultdict(int)
                for i,j,c in [(x-1,y,2-7*x),(x,y-1,2-7*y)]:
                    pos=tuple(sorted((i,j)))
                    if pos in new:costs[pos]+=c
                if costs:M.append(dict(costs))
            assert rank(M)==len(M)==len(new)-(r%2),(a,r,len(M),len(new))
            if r%2:
                l=(r+1)//2
                assert rank(M+[{(-l,-l):1}])==len(new)
            n+=1
    print('Compatible derivative systems and midpoint parameters',n)

def sizes():
    A=B=C=0
    for k in range(1,61):
        for r in range(k+1):
            for a in range(k+1):
                d=2*k;n=7*d
                assert n-2>=2*(k+a+r)
                assert d+r*n-2*(k-r)>=(2*(a+2*r)-1 if r else 0)
                assert d+r*n-(k-r)>=k-r-1
                if r:assert d+r*n+2*r-2*a>=0
                A+=1
        for a in triples(k):
            i=min([1,2],key=lambda j:a[j])
            D=2*k
            assert D-2*a[i]>=a[0]+2*a[i]
            m=max(4*k+1,2*k*(k+1)+(2*k+3+6)//7)
            E=7*m-2-2*k
            for j in range(3):
                b=E-a[j]-(j==0)-7*D
                assert b>=(7*D-2*(j==i))*k-a[j]
            m=4*k+2
            for j in range(3):
                w=m-a[j]-(j==0)-D-2*(j==i)
                assert w-k>=k-a[j]
                assert 2*(3*m-1-k-3*D-2)+w>=k-a[j]
            B+=1
            i=min([0,1],key=lambda j:a[j])
            d=2*k
            m=4*k+9
            g=(m-2,m,m+1)
            G=[x-d-2*(i==j) for j,x in enumerate(g)]
            assert 2*min(G)>=2*k+max(G[1:])
            assert d-2*a[i]>=a[2]+2*a[i]
            if i==1:
                v=min(G)-2*k
                assert v>=3 and d+a[1]+v>=2*k+a[1]+2 and G[0]==G[1]==G[2]-3
            C+=1
    print('Lift bounds, diagonal colors, and grouped symbols',A,B,C)

if __name__=='__main__':
    one_chart()
    compatible()
    sizes()
    for k,a,d in [(1,0,2),(1,1,2),(1,1,4),(2,1,2)]:
        check_product(k,a,d)
    if '--extended' in sys.argv:
        for a in (0,1,2):check_product(2,a,4,True)
    print('All checks passed.')

