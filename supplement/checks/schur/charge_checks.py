"""Independent coefficient certificates for J_9 and J_10,J_11 and the one-hole obstruction.
Only Python 3.10+ stdlib. Orbit labels are (shift, derivative).
Each retained vector is a combination of actual ordered coefficients;
discarding arbitrary vectors or entire degree slices only weakens the bound.
"""
from itertools import combinations
from functools import cache
from collections import defaultdict
from math import prod
from ideal_checks import bare_coefficient, parity
from itertools import product
if not __debug__: raise RuntimeError('Please enable assertions')
p=65521
assert all(p%k for k in range(2,257))


def row_reduce(piv,v):
    v={s:x%p for s,x in v.items() if x%p}
    while v:
        u=min(v)
        z=v[u]
        if u not in piv:
            b=pow(z,-1,p)
            piv[u]={s:x*b%p for s,x in v.items()}
            break
        for s,x in piv[u].items():
            y=(v.get(s,0)-z*x)%p
            if y: v[s]=y
            else: v.pop(s,None)


def j_rank(k,limit=2,B=3,verbose=False):
    rows=[(d,r) for d in range(-2,k+limit) for r in range(3) if d+r>=0]
    disp=[d for d,r in rows]
    # From an infinite list only entries through d_k+limit can occur.
    last=sum(d<=disp[k-1]+limit for d in disp)
    dims=[0]*(limit+1)
    for u in combinations(range(last),k):
        a=sum(disp[i] for i in u)-sum(disp[:k])
        if a<=limit: dims[a]+=1
    V={0:{0:{(0,0,0):1}}}
    @cache
    def options(m,kind):
        bounds=last if kind else k
        return [(i,(m>>i).bit_count()&1,m|(1<<i)) for i in range(bounds) if not m>>i&1]
    for i in range(k):
        U=defaultdict(dict)
        cap=limit if i==k-1 else B
        for e,piv in V.items():
            m=2*i+disp[i]
            stop=m+cap-e
            @cache
            def edges(A,C,R):
                t=[]
                for a,ia,A1 in options(A,False):
                    for c,ic,C1 in options(C,False):
                        b=a+c
                        if b>stop+2: break
                        for j,ij,R1 in options(R,True):
                            d,r=rows[j]
                            x=d+b
                            if x>stop: break
                            if r>b: continue
                            z=(1,b,b*(b-1))[r]*(-1)**(ia+ic+ij)
                            f=x+e-m
                            assert f>=0
                            # Exchange of the two Vandermonde copies.
                            t.append((f,(min(A1,C1),max(A1,C1),R1),z))
                return t
            for v in piv.values():
                tmp=defaultdict(lambda: defaultdict(int))
                for s,z in v.items():
                    for f,b,t in edges(*s):
                        tmp[f][b]+=z*t
                for f,y in tmp.items(): row_reduce(U[f],y)
            edges.cache_clear()
        V=U
        if verbose: print(i+1, [len(V[f]) for f in range(cap+1)],flush=True)
    ranks=[len(V[f]) for f in range(limit+1)]
    print('formal determinants, N, bandwidth, dimensions, recovered:',k,B,dims,ranks,flush=True)
    return dims,ranks


def small_hole():
    A=tuple(sorted((a-r,r) for r in range(3) for a in range(3)))
    tests=[[(5,8,11,13,14)],[(5,8,12,13,14),(5,9,11,13,14)],
           [(5,9,12,13,14),(6,8,12,13,14),(6,9,11,13,14)]]
    from itertools import permutations
    for e,ys in enumerate(tests):
        cols=[A[:j]+A[j+1:] for j,r in enumerate(A) if r[0]==2-e]
        M=[[bare_coefficient(c,(0,1,2)+x,14)for c in cols] for x in ys]
        assert len(cols)==len(ys)==e+1
        det=sum(parity(v)*prod(M[i][j] for i,j in enumerate(v))
                for v in permutations(range(e+1)))
        print('b=3, h=1; excess, minor', e,det)
        assert abs(det)==(84770313799680,8790982790057156180831109120,
                           3074540160877719124356554190399505170432)[e]


def active_boundary():
    # Duplicates vanish after wedging. e<=2, s=1,2,3, so L_alpha(s) is a delta.
    for e in (0,1,2):
        labels=[(j,t) for j in range(-1,e+2) for t in (1,2,3)]
        sets=[Q for Q in combinations(labels,8) if sum(j for j,t in Q)==e-1]
        allowed=[Q for Q in sets if all(t>j for j,t in Q)]
        piv={}
        rows={}
        for Q in sets:
            c=defaultdict(int)
            for s in range(1,e+2):
                for i,(j,t) in enumerate(Q):
                    if j<s or s!=t: continue
                    rest=Q[:i]+Q[i+1:]
                    for inc in product(range(j-s+1),repeat=7):
                        if sum(inc)!=j-s: continue
                        word=tuple((d+b,r) for (d,r),b in zip(rest,inc))
                        if len(set(word))<7: continue
                        c[s,tuple(sorted(word))]+=(-1)**i*parity(word)*(-2)**inc.count(1)
            rows[Q]={k:y for k,y in c.items() if y}
            row_reduce(piv,c)
        print('active e, cols, boundary lower rank, allowed',e,len(sets),len(piv),len(allowed))
        assert all(not rows[Q] for Q in allowed)
        assert (len(sets),len(piv),len(allowed))==[(3,2,1),(12,10,2),(42,38,3)][e]
        if e==2:
            coeffs=[-1,2,2,2,-2,1,2]
            words=['123/123/3//2','123/123//23/','123/13/23/2/','123/23/12/3/',
                   '123/23/13/2/','123/23/23/1/','23/123/123//']
            err=defaultdict(int)
            for val,word in zip(coeffs,words):
                Q=tuple((j,int(t)) for j,s in enumerate(word.split('/'),-1) for t in s)
                assert Q not in allowed
                for k,c in rows[Q].items(): err[k]+=val*c
            assert not any(err.values())
            print('extra vector, integral residual exactly zero.')


def run():
    small_hole()
    active_boundary()
    for k,e in ((9,1),(10,2),(11,2)):
        dims,ranks=j_rank(k,e,B=3)
        assert dims==ranks


if __name__=='__main__':
    run()

