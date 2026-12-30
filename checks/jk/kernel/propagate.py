"""One-variable deletion and total derivative on left-normalized labels."""
from localspace import *
def H(T,b,kind,p,shift=0):
    # All generators in left convention, derivatives divided by factorials.
    out={}
    k=len(T)
    q=p if kind=='D' else p//2
    for i,(h,t) in enumerate(T):
        j=k-1+h-b
        if j<0:continue
        U=T[:i]+T[i+1:]
        for m in range(j+1):
            c0=(-1)**(k-1+i)
            for A,c in retained(U,q,m).items():
                extend(out,single(A,j-m,t,q,m if kind=='D' else 0,shift),c*c0)
    return out
@cache
def single(A,j,t,q,m,shift=0):
    if t==0:return {u:c*(-1)**j for u,c in rise(A,j).items()}
    V={}
    for l in range(j+1):
        f=choose(q*(len(A)+3*shift)-l-m,t)
        if f:
            for B,c in factor(A,q,l).items():
                extend(V,factor(B,1-q,j-l),c*f)
    return V
@cache
def lin(k,e,l,typ,p):
    A=labels(k,e)
    B=labels(k-1,l) if l>=0 else labels(k,e-1)
    idx={u:i for i,u in enumerate(B)}
    M=fmpz_mat(len(B),len(A))
    for j,T in enumerate(A):
        for v,c in (deriv(T) if l<0 else H(T,base(k)+e-base(k-1)-l,typ,p)).items():
            M[idx[v],j]=c
    return M
def cleanup():
    for fn in (rise,retained,single,nonempty,factor,lin):fn.cache_clear()
