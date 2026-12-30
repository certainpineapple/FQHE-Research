"""Memory-bounded replay of joint_gate and joint_boot.
Only the coefficient backend and memoization are changed. Compare joint_gate.py L20-39.
All the original calls with their prescribed orders and grids are used.
"""
from verify_extend import compact,CO,log,gc
import joint_gate as g
import numpy as np
from functools import cache
@cache
def plan(l,e):
    t=g.base(l)+e
    A=compact(l,t)
    powers=CO(l,t,t-g.base(l-1));assert len(A)==len(powers)
    # A zero first triple is equivalent to three leading zero nibbles.
    ids=np.flatnonzero((powers&4095)==0)
    T=[tuple((int(x)>>(4*i))&15 for i in range(3,l)) for x in powers[ids]]
    todo=[]
    while T and T[0]:
        D={}
        take=[];power=[]
        for i,s in enumerate(T):
            for h,b in enumerate(s):
                if h and b==s[h-1]:continue
                v=s[:h]+s[h+1:]
                power.append(b);take.append(D.setdefault(v,len(D)))
        todo.append(tuple(np.array(a,dtype=np.int64) for a in (take,power,np.cumsum([0]+[len(set(s)) for s in T])[:-1])))
        T=list(D)
    return A[ids],todo
def install():
    g.plan=plan
    orig=g.Tree.mk
    def mk(*a,**kw):
        ret=orig(*a,**kw)
        if g.retained.cache_info().currsize>3000:g.cleanup()
        gc.collect()
        return ret
    g.Tree.mk=mk


def low_order_centers():
    """JK15. Keep the order-zero sector for three electrons at four and five centers."""
    t = g.Tree()
    assert t.mk(4,3,3,4,-1,2,1,'Ddec',30).dim == 0
    for j in (4,5):
        assert t.mk(1,j,-2,-2,0,0,1,'A',3).dim == 2
        assert t.mk(2,j,-2,0,0,1,1,'B',12).dim == 6
        assert t.mk(2,j,-1,1,1,1,2,'C',25).dim == (11 if j == 4 else 12)
        assert t.mk(3,j,-1,1,0,1,1,'E',12).dim == 2
        assert t.mk(3,j,0,2,1,2,2,'F',16).dim == 15
        assert t.mk(4,j,3,3,-1,1,0,'Ddec',25).dim == 0


if __name__ == '__main__':
    install()
    low_order_centers()
    print('JK15: three, four, five centers checked without excluding the order-zero sector.')
    g.test()
