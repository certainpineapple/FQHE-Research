"""Local checks of the assignment examples. Uses exact integer ranks."""
from one_center import *
from res_space import deg
def localcols(l,e,Z):
    assert len(Z)==l
    f=[1]
    for z in Z:
        f.append(0)
        for i in range(len(f)-1,0,-1):f[i]-=f[i-1]*z
    @cache
    def col(h,t):
        if h+t==0:
            return [comb(i+t+1,t+1)*f[l-1-i-t] if i+t+1<=l else 0 for i in range(l)]
        p=col(h-1,t)
        return [x-p[-1]*y for x,y in zip([0]+p[:-1],f[:0:-1])]
    return [fmpz_mat([col(h,t) for h,t in T]).det() for T in inputs(l,e)]
