"""Necessary highest-weight coefficient tests on ordinary triple-vanishing polynomials."""
from localspace import cache, fmpz_mat, nmod_mat, extend, defaultdict, comb, prod
from itertools import combinations_with_replacement
from collections import Counter
def adm(n,m,t,u=-2,v=-2):
    if n==0:
        if t==0:yield ()
        return
    # largest extension bounded by m, m, m-2, ...
    if t>n*m-2*((n-1)**2//4):return
    for a in range(max(u+2,v),min(t//n,m)+1):
        for z in adm(n-1,m,t-a,v,a):yield (a,)+z
def lead(N,t,orders,reverse=False):
    D=t-orders[-1]
    assert 2*t<=N*D
    def valid(z):
        h=0
        for i,y in enumerate(z[:N-1],1):
            h+=y
            if h<orders[i]:return False
        return True
    lists=defaultdict(list)
    for a in range(D+1):
        for b in range(a,D+1):
            for c in range(b,D+1):
                if c-a>1:lists[a+b+c].append(((a,b,c),6 if a<b<c else 3))
    basis=[y for y in adm(N,D,t) if valid(y)]
    index={y:i for i,y in enumerate(basis)}
    M=len(basis)
    @cache
    def rec(z):
        if not valid(z):return {}
        row={}
        for i in (range(N-3,-1,-1) if reverse else range(N-2)):
            if z[i+2]-z[i]>1:continue
            q=sum(z[i:i+3])
            for y,m in lists[q]:
                w=tuple(sorted(z[:i]+y+z[i+3:]))
                extend(row,rec(w),-m if q%3==0 else -m//3)
            return row
        return {index[z]:1}
    def high(z):
        R={}
        for i,m in Counter(z).items():
            if i<D:
                y=list(z)
                y[y.index(i)]+=1
                extend(R,rec(tuple(sorted(y))),m*(i+1))
        return R
    def mat(V):
        W=[a for a in V if a]
        X=fmpz_mat(len(W),M)
        for i,a in enumerate(W):
            for j,c in a.items():X[i,j]=c
        return X
    assert M
    rows=[]
    for z in adm(N,D,t-1):
        rows.append(high(z))

    for z in (adm(N-9,D,t-39) if N>=9 else []):
        v={}
        for a in [(0,0,2,2,5,5,7,9,9),(0,0,2,2,4,6,7,8,10)]:
            if a[-1]<=D:extend(v,rec(tuple(sorted(a+z))),1)
        rows.append(v)

    @cache
    def tail(n,t):
        return tuple(x for x in combinations_with_replacement(range(D+1),n) if sum(x)==t)
    def probe(left,right):
        out={}
        from itertools import permutations
        for p,cp in left:
            for q,cq in right:
                for x in tail(len(q),t-sum(p)):
                    y=rec(tuple(sorted(p+x)))
                    if not y:continue
                    mul=sum(prod(comb(i,j) for i,j in zip(u,q)) for u in set(permutations(x)))
                    extend(out,y,cp*cq*mul)
        return out
    def l(*p):
        return [(p,1)]
    B=l(0,0);S=l(0);W=l(0,0,2,2);V=l(0,0,2,2,4)
    H=l(0,0,2,2,4,6);G=[(H[0][0],2),((0,0,2,2,5,5),1)]


    def check(tag,added,expected=0):
        X=mat(rows+added)
        null=[M-nmod_mat(X,p).rank() for p in (65521,65519)]
        print(N,t,'D',D,'cols',M,tag,'left',null,flush=True)
        assert null==[expected]*2
    if N==8:
        # The one-dimensional HW candidate is nonzero but has zero G,7,8.
        R=probe([(x+(7,),a) for x,a in G],S)
        X=mat(rows)
        assert X.rank()==M-1 and mat(rows+[R]).rank()==M-1
        check('G,7,8', [R],1)
    elif N==9:
        K=[probe(W,V)]
        K+=[probe(l(0,0,2,2,4,i,j),B) for i in range(6,11) for j in range(i,11)]
        check('WV and VBSS',K)
    elif N==11:
        K=[probe(l(0,0,2,2,4,i,j),W) for i in range(6,D+1) for j in range(i,D+1)]
        check('VWSS',K,1)
        check('VWSS and W(WBS)',K+[probe([(x+(7,),a) for x,a in G],W)])
        @cache
        def zz(i):
            return range(max(0,i-D),min(D,i)+1)
        for i,j in combinations_with_replacement(range(6,D+1),2):
            for a in range(13,2*D+1):
                b=t-8-i-j-a
                if b<a or b>2*D:continue
                w={}
                for r in zz(a):
                    for q in zz(b):
                        extend(w,rec(tuple(sorted((0,0,2,2,4,i,j,r,a-r,q,b-q)))),1)
                K.append(w)
        check('VWSS and VBBSS',K)
    else:
        check('plain',[])
    rec.cache_clear()
if __name__ == '__main__':
    assert __debug__
    for reverse in (False,True):
        lead(8,29,[0,0,0,2,4,8,14,21],reverse)
