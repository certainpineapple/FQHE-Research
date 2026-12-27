"""Integer coefficients of the actual sphere projection (9) and the first block (6)."""
from functools import lru_cache
from math import prod
def value(ops,ax,F=None):
    n=len(ops)
    @lru_cache(None)
    def go(A,B,T):
        if not T:return 1
        x=ax[n-T.bit_count()]
        val=0
        for i,(d,r) in enumerate(ops):
            if not (T>>i)&1:continue
            b=x-d
            if b<0 or b>2*n-2:continue
            if F is None:
                w=prod(b-t for t in range(r))
            else:
                w=prod(x+1+t for t in range(r))*prod(F-x+1+t for t in range(2-r))
            if w==0:continue
            for j in range(max(0,b+1-n),min(n,b+1)):
                k=b-j
                if not(A>>j&1 and B>>k&1):continue
                U,V=A^(1<<j),B^(1<<k)
                count=(A% (1<<j)).bit_count()+(B% (1<<k)).bit_count()+(T% (1<<i)).bit_count()
                val+=(-1)**count*w*go(min(U,V),max(U,V),T^(1<<i))
        return val
    return go(*[(1<<n)-1]*3)
def run():
    low=((-2,2),(-1,1),(-1,2),(0,0),(0,1),(0,2))
    rows=sorted((a-r,r)for a in range(3)for r in range(3))
    six=value(low,(0,1,2,5,8,10))
    nine=value(rows,(0,1,2,5,8,11,14,15,16),16)
    print('six / nine',six,nine,flush=True)
    assert six==407952 and nine==16723648428182784
if __name__=='__main__':run()

