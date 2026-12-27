"""Small local entries used in groups.md. Standard-library Python."""
from readout import row

DATA = (
    ((1,1,1),(0,1,2),132),
    ((1,2,1),(0,1,2,6),-684),
    ((1,1,2),(0,1,2,5),3240),
    ((1,2,2),(0,1,2,5,8),22392),
    ((2,2,2),tuple(range(2,8)),-2515968),
    ((3,3,3),tuple(range(4,13)),-621242556480),
)


def verify():
    if not __debug__:
        raise RuntimeError("Do not use -O")
    for m,xs,target in DATA:
        k=sum(m)
        lab=[(i-r,r) for r in range(3) for i in range(m[r])]
        assert len(xs)==k and sum(xs)==k*(k-1)+sum(d for d,r in lab)
        assert tuple(sorted(set(xs)))==xs
        v=row(xs,[tuple(range(k))],lab,reverse_order=True)[0]
        assert v==target
        print(m,xs,'Rloc',m[1]+2*m[2],'B coefficient',v,flush=True)


def capacity(s):
    return 2*(2*s//3) if s>=0 else -1


def polar_bound(ell):
    active=min(ell,3*(ell+2)//5)
    return 12*active+6+(3*((ell+1)//2)+1)//2


if __name__=="__main__":
    verify()
