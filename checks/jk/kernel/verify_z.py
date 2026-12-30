"""Independent Z0 verifier. Sparse generation using legal prefix bounds only.
Rebuild 12,14 vanishing ranks, the exceptional W,V,G restrictions and sign factors.
All modular assertions below certify full column ranks. For d=29 use exact Q.
"""
from itertools import combinations_with_replacement,permutations
from math import prod,comb
from functools import lru_cache
from collections import Counter
from flint import fmpz_mat,nmod_mat
p=65521
def check(n,t,want):
    floor=[0,0,0,2,4,8,14,21,29,39,50,62,76,90][:n]
    cap=t-floor[-1]
    def allowed(N,T,cut):
        def rec(A,total):
            m=len(A);k=N-m
            if k==0:
                if total==0:yield A
                return
            h=max(A[-1] if m else 0,A[-2]+2 if m>1 else 0,cut[m+1]-(T-total) if m+1<len(cut) else 0)
            if total>k*cap-2*((k-1)**2//4):return
            for a in range(h,min(cap,total//k)+1):
                yield from rec(A+(a,),total-a)
        yield from rec((),T)
    basis={u:i for i,u in enumerate(allowed(n,t,floor))}
    M=len(basis);assert M==want,(M,want)
    blocks={}
    for v in combinations_with_replacement(range(cap+1),3):
        a,b,c=v;w=sum(v)
        if c-a>1:
            blocks.setdefault(w,[]).append((v,(6 if a<b<c else 3)//(1 if w%3==0 else 3)))
    small=(n==8)
    # Compress each row into lanes; no cross-lane carry or borrow at any step.
    mask=sum(1<<(32*j) for j in range(M));lo=65535*mask
    def neg(x):
        if not x:return 0
        x=p*4096*mask-x
        for _ in range(3):x=(x&lo)+15*((x>>16)&lo)
        return x
    def legal(u):
        s=0
        for i,a in enumerate(u[:-1],1):
            s+=a
            if s<floor[i]:return False
        return True
    import zlib
    permanent={}
    @lru_cache(maxsize=14500)
    def val(u):
        if not legal(u):return 0
        key=bytes(u)
        if key in permanent:
            data=permanent[key]
            return int.from_bytes(zlib.decompress(data,-11),'little') if data else 0
        if u in basis:return 1<<((128 if small else 32)*basis[u])
        # Use the leftmost bad triple.
        i=next(j for j in range(n-2) if u[j+2]<=u[j]+1)
        a=u[:i]+u[i+3:]
        z=sum(m*val(tuple(sorted(a+v))) for v,m in blocks.get(sum(u[i:i+3]),()))
        if small:return -z
        res=neg(z)
        if res:
            c=zlib.compressobj(1,zlib.DEFLATED,-11,2)
            permanent[key]=c.compress(res.to_bytes((res.bit_length()+7)//8,'little'))+c.flush()
        else:permanent[key]=b''
        if len(permanent)%40000==0:print('merged',n,t,len(permanent))
        return res
    def read(z):
        if small:
            row=[]
            for j in range(M):
                a=(z+2**127)%2**128-2**127
                row.append(a);z=(z-a)>>128
            assert z==0
            return row
        import struct
        r=struct.unpack('<%dI'%M,z.to_bytes(4*M,'little'))
        assert max(r)<2**31
        return list(r)
    rows=[]
    for u in allowed(n,t-1,[0]):
        z=0
        for x,m in Counter(u).items():
            if x<cap:
                v=list(u);v.remove(x);v.append(x+1)
                z+=(x+1)*m*val(tuple(sorted(v)))
        if z:rows.append(read(z))
    a9=((0,0,2,2,4,6,7,8,10),(0,0,2,2,5,5,7,9,9))
    if n>=9:
        for u in allowed(n-9,t-39,[0]):
            rows.append(read(sum(val(tuple(sorted(u+v))) for v in a9)))
    def rank(R):
        return fmpz_mat(R).rank() if small else nmod_mat(R,p).rank()
    r=rank(rows)
    print('ordinary',n,t,'cap,columns,rows,rank',cap,M,len(rows),r,'cache',val.cache_info())
    W=(0,0,2,2);V=W+(4,);G=[(W+(4,6,7),2),(W+(5,5,7),1)]
    def probe(P,Q):
        # Set the first center to zero, second to one and read the relative monomial.
        row=[0]*M
        for tail in combinations_with_replacement(range(cap+1),len(Q)):
            if sum(tail)+sum(P)!=t:continue
            u=tuple(sorted(P+tail))
            a=val(u)
            if not a:continue
            weight=sum(prod(comb(x,y) for x,y in zip(c,Q)) for c in set(permutations(tail)))
            row=[(a0+weight*b0)%p for a0,b0 in zip(row,read(a))]
        return row
    if n==8:
        R=read(sum(c*val(tuple(sorted(u+(8,)))) for u,c in G))
        assert r==rank(rows+[R])==M-1
        print('G78 rational ranks',r,rank(rows+[R]))
    elif n==9:
        R=[probe(W,V)]+[probe(V+(i,j),(0,0)) for i,j in combinations_with_replacement(range(6,cap+1),2)]
        assert rank(rows+R)==M
        print('WV,VBSS',rank(rows+R))
    elif n==11:
        R=rows+[probe(V+(i,j),W) for i,j in combinations_with_replacement(range(6,cap+1),2)]
        WR=[sum(c*x for c,x in zip([2,1],v)) for v in zip(*(probe(u,W) for u,c in G))]
        F=[]
        for i,j in combinations_with_replacement(range(6,cap+1),2):
            for a in range(13,2*cap+1):
                b=t-sum(V)-a-i-j
                if a<=b<=2*cap:
                    z=sum(val(tuple(sorted(V+(i,j,x,a-x,y,b-y)))) for x in range(max(0,a-cap),min(cap,a)+1)
                          for y in range(max(0,b-cap),min(cap,b)+1))
                    F.append(read(z))
        print('VWSS, +G7W, +VBBSS',rank(R),rank(R+[WR]),rank(R+F))
        assert rank(R+[WR])==rank(R+F)==M
    else:assert r==M
    val.cache_clear()
for item in [(8,29,7),(9,39,21),(11,62,63),(12,75,86),(14,105,126),(14,106,419)]:
    check(*item)
