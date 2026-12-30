"""JK9 template-domain and sign cross-check, single-thread, read-only source.
Run with python -B -X utf8 jk9_grid.py.
The original trace polynomial is compared at one exact, centered root list
per k to an independently enumerated, cleared-denominator ordered sum.
An evaluation is not a coefficient identity. See jk9.py for those.
"""
import os,sys,gc
from pathlib import Path
from itertools import product,combinations,permutations
from functools import lru_cache
from collections import Counter,defaultdict
from math import comb,prod
from time import perf_counter
here=Path(__file__).resolve().parent
base=Path(__file__).resolve().parent.parent/'kernel'
sys.path.insert(0,str(base))
from flint import fmpz_mat,ctx
ctx.threads=1
assert __debug__
start=perf_counter()
def sequences(size,budget,m=0):
    # increasing powers within a derivative type, sum <= budget
    if size==0:
        if budget>=0:yield ()
        return
    mx=(budget-comb(size,2))//size
    for a in range(m,mx+1):
        for y in sequences(size-1,budget-a,a+1):yield (a,)+y
def ours(k,h,cap):
    for mask in product((0,1),repeat=2*h):
        nc=k-h-sum(mask)
        if nc<0:continue
        minweight=comb(k,2)+9*comb(h,2)-sum(mask)-sum(mask[1::2])
        for nd in range(nc+1):
            no=nc-nd
            budget=cap-minweight+nd
            for plain in sequences(no,budget-comb(nd,2)):
                for deriv in sequences(nd,budget-sum(plain)):
                    left=budget-sum(plain)-sum(deriv)
                    T=tuple(sorted([(u,0) for u in plain]+[(u-1,1) for u in deriv]))
                    for e in product(range(left+1),repeat=h):
                        if sum(e)>left:continue
                        t=cap-left+sum(e)
                        info=tuple(mask[2*i:2*i+2]+(e[i],) for i in range(h))
                        yield t,info,(mask,T,e)
def delta(roots):
    return prod(y-x for x,y in combinations(roots,2))
def original(k):
    # Execute the unmodified definitions up to but not including the source
    # script's main call. This selects the command-line k without modifying
    # the source. No original pattern or trace code is used for our side.
    path=base/'pair_all_templates.py'
    body=path.read_text(encoding='utf-8-sig')
    prefix,marker,end=body.partition("if __name__=='__main__':run(sys.argv[2])")
    assert marker and not end.strip()
    ns=dict(__name__='__main__',__file__=str(path))
    previous=sys.argv
    try:
        sys.argv=[str(path),str(k),'exact']
        exec(compile(prefix,str(path),'exec'),ns)
    finally:sys.argv=previous
    return ns
def audit(k,cap):
    ns=original(k)
    byweight=defaultdict(set);ordered=Counter();fixed=Counter()
    for h in (1,2):
        for t,info,pat in ours(k,h,cap):
            ordered[h]+=1
            if h==2 and info[0]==info[1]:fixed[h]+=1
            if info==tuple(sorted(info)):byweight[t].add(pat)
    assert all(comb(k,2)+9*comb(h,2)-2*(k-h)>cap for h in range(3,k+1))
    for t in range(cap+1):
        ref=list(ns['patterns'](1,t))+list(ns['patterns'](2,t))
        assert len(ref)==len(set(ref)) and set(ref)==byweight.get(t,set())
        if t<comb(k,2)-4:assert not ref
    if k<6:
        assert not byweight
        print('k',k,'no low templates',flush=True)
        return 0
    X=(1,2,4,5,7,9,12,13)[:k-1]
    X=X+(-sum(X),)
    assert len(set(X))==k and sum(X)==0
    E=[sum(prod(t) for t in combinations(X,i)) for i in range(1,k+1)]
    L=[prod(x-y for y in X if y!=x) for x in X]
    V=delta(X)
    assert prod(L)**2==V**4
    A=[(l*l,l*sum(l//(x-y) for y in X if y!=x)) for x,l in zip(X,L)]
    @lru_cache(128)
    def coeffs(mask,T):
        h=len(mask)//2
        ans=[]
        for mark in permutations(range(k),h):
            order=mark+tuple(j for j in range(k) if j not in mark)
            parity=sum(u>v for u,v in combinations(order,2))
            W=tuple(X[i] for i in mark)
            M=[]
            for i in order[h:]:
                row=[X[i]**(a+b)*A[i][b] for a,b in T]
                for j,p in enumerate(mark):
                    for b in (0,1):
                        if mask[2*j+b]:
                            q,r=divmod(A[i][b],X[i]-X[p])
                            assert not r
                            row.append(q)
                M.append(row)
            z=int(fmpz_mat(M).det())
            ans.append((W,(-1)**parity*delta(W)**9*prod(L[i]**2 for i in mark)*z))
        return ans
    total=0
    for t,items in sorted(byweight.items()):
        nz=0
        for mask,T,e in sorted(items):
            h=len(e)
            u=sum(c*prod(w**p for w,p in zip(W,e)) for W,c in coeffs(mask,T))
            value,rem=divmod(u,V**3)
            assert not rem
            sign=(-1)**(comb(k,2)+len(T)*h+(sum(mask[:2]) if h==2 else 0))
            f=ns['trial'](mask,T,e)
            assert int(f(*E))==sign*value,(k,t,mask,T,e)
            if value:nz+=1
        total+=len(items)
        print('exact single-point comparison k,t,rows,nonzero',k,t,len(items),nz,flush=True)
        ns['wedge'].cache_clear()
    print('k',k,'X',X,'single',ordered[1],'double ordered',ordered[2],
          'fixed',fixed[2],'representatives',total,'seconds',round(perf_counter()-start,2),flush=True)
    assert total==ordered[1]+(ordered[2]+fixed[2])//2
    coeffs.cache_clear()
    for key in ('tracepow','block','double','vectors0','jk','wedge'):
        ns[key].cache_clear()
    return total
if __name__=='__main__':
    count=0
    for k in range(4,10):
        count+=audit(k,k*(k-4))
        gc.collect()
    assert count==5862
    print('COMPLETE',count)
