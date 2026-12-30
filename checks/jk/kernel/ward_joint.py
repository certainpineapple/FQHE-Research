"""Symmetric coefficient reconstruction for joint constraints, p=2 only.
All rank computations give necessary-condition bounds over Q. See the local support and counting proofs in Paper XII."""
from mix import *
import numpy as np
from time import perf_counter
from collections import Counter
T0=perf_counter()
def out(*a):print(int(perf_counter()-T0),*a,flush=True)
def z(r,c):return np.zeros((r,c),dtype=np.int64)
def ker(M):
    F=nmod_mat(M.tolist(),prime)
    U,n=F.nullspace()
    return np.asarray(U.tolist(),dtype=np.int64)[:,:n].copy()
def piv(M):
    U,r=nmod_mat(M.tolist(),prime).rref()
    return [next(i for i,v in enumerate(y) if v) for y in U.tolist()[:r]]
def floor(k):return max(0,base(k))
@cache
def terms(k,t,D):
    if not k:return ((),) if not t else ()
    if t<0 or t>k*D:return ()
    return tuple(q+(i,) for i in range((t+k-1)//k,min(t-floor(k-1),D)+1) for q in terms(k-1,t-i,i))
@cache
def idx(k,t,D):return {a:i for i,a in enumerate(terms(k,t,D))}
def step(k,t,D,A,mode):
    """mode d=D, r=R_D, m=sum x."""
    i0=idx(k,t,D)
    assert len(i0)==A.shape[0]
    dst=terms(k,t+(-1 if mode=='d' else 1),D)
    B=z(len(dst),A.shape[1])
    J=[([],[],[]) for i in range(D+1)]
    for i,s in enumerate(dst):
        for a,c in Counter(s).items():
            if (a==D if mode=='d' else a==0):continue
            b=list(s);b[b.index(a)]+=1 if mode=='d' else -1
            j=i0.get(tuple(sorted(b)))
            if j is None:continue
            x,y,w=J[a];x.append(i);y.append(j)
            w.append(c*({'d':a+1,'r':D-a+1,'m':1}[mode]))
    for x,y,w in J:
        if x:B[x]+=np.array(w,dtype=np.int64)[:,None]*A[y]
    return B%prime
def solve(k,t,D,b):
    """Left inverse to d on degree t with cap D, 2t>kD."""
    assert 2*t>k*D
    if t>k*D:return z(0,b.shape[1])
    h=2*t-k*D
    V=[]
    for i in range(1,k*D-t+2):
        b=step(k,t+i-2,D,b,'r')
        V.append(b)
    B=z(*b.shape)
    for i in reversed(range(1,k*D-t+2)):
        B=(V[i-1]-B)*pow(i*(h+i-1),-1,prime)%prime
        if i>1:B=step(k,t+i-1,D,B,'d')
    return B
def coeff(k,t,D,s,U):
    """Sorted composition s, include out-of-range zeros."""
    i=idx(k,t,D).get(tuple(sorted(s)))
    return U[i] if i is not None else z(1,U.shape[1])[0]
def op(A,k,e,v):
    return np.hstack([u@np.asarray(lin(k,e,v,s,2).tolist(),dtype=np.int64)%prime for u,s in zip(np.hsplit(A,2),'DJ')])
@cache
def joint_coeff(k,t):
    e=t-base(k); n=2*len(labels(k,e));D=t-floor(k-1)
    if k==1:return np.asarray(joint(k,e,0).tolist(),dtype=np.int64)
    m=(2*t+k-1)//k if t else 0
    A=z(len(terms(k,t,D)),n)
    u=len(terms(k,t,m-1)) if m else 0
    i=u
    for j in range(m,D+1):
        B=joint_coeff(k-1,t-j)
        r=len(terms(k-1,t-j,j))
        assert r==len([s for s in terms(k,t,D) if s[-1]==j])
        if r:A[i:i+r]=op(B[:r],k,e,t-j-base(k-1))
        i+=r
    assert i==len(A)
    if u:
        d=m-1
        v=len(terms(k,t-1,d))
        b=-step(k,t,D,A,'d')[:v]
        if t>floor(k):
            b+=op(joint_coeff(k,t-1)[:v],k,e,-1)
        A[:u]=solve(k,t,d,b)
    if k>=9:out('joint',k,t,A.shape)
    return A
def shell(k,t,top,child,expect=None):
    """Input the allowed whole subspace on k-1 at degree top.
    Output a bound for the translation-invariant component and modular coefficient vectors."""
    D=t-floor(k-1);m=t-top
    assert m>0 and 2*t>k*(m-1) and m<=D and len(child)==len(terms(k-1,top,top-floor(k-2)))
    out('start',k,t,D,m,child.shape)
    n=child.shape[1]
    # Y^m determines every higher coefficient.
    A=z(len(terms(k,t,D)),n)
    F=child
    for j in range(m,D+1):
        r=len(terms(k-1,t-j,j))
        h=len(terms(k,t,j-1))
        A[h:h+r]=F[:r]
        F=step(k-1,t-j,t-j-floor(k-2),F,'d')*(-pow(j+1,-1,prime))%prime
        F=F[:len(terms(k-1,t-j-1,t-j-1-floor(k-2)))]
    defects=[]
    for i,s in enumerate(terms(k-1,top,top-floor(k-2))):
        if s[-1]>m:defects.append(child[i]-coeff(k,t,D,s+(m,),A))
    if defects:
        C=ker(np.asarray(defects)%prime)
        A=A@C%prime
        out('exchange',k,t,A.shape)
    u=len(terms(k,t,m-1));v=len(terms(k,t-1,m-1))
    if u:
        b=-step(k,t,D,A,'d')[:v]
        A[:u]=solve(k,t,m-1,b)
    if A.shape[1]==0:
        if expect is not None:assert expect==0
        out('result',k,t,A.shape)
        return A
    C=ker(step(k,t,D,A,'d'))
    A=A@C%prime
    out('result',k,t,A.shape)
    if expect is not None:assert A.shape[1]==expect
    return A
def nxt(k,t,Q):
    D=t-floor(k-1)
    assert len(Q)==len(terms(k,t-1,D-1))
    A=z(len(terms(k,t-1,D)),Q.shape[1]);A[:len(Q)]=Q
    return step(k,t-1,D,A,'m')
def run():
    A=joint_coeff(10,50)
    out('joint done')
    I=piv(A[::8])
    assert len(I)==426
    for k,e,total in [(11,0,6),(11,1,24),(12,0,2),(12,1,18),(13,0,6)]:
        assert rank(joint(k,e,0))==total==2*len(labels(k,e))
    out('joint ranks verified')
    A=A[:,I]
    out('10 50 rank',A.shape[1])
    shell(11,57,50,A,0)
    W=z(0,0)
    for t in range(58,61):
        B=shell(11,t,50,A,[6,18,74][t-58])
        W=np.hstack([nxt(11,t,W),B]) if t>58 else B
    shell(12,70,60,W,0)
    S=shell(12,71,60,W,2)
    V=np.hstack([nxt(12,72,S),shell(12,72,60,W,16)])
    for t in range(84,87):shell(13,t,72,V,6 if t==86 else 0)
    out('all joint tests passed')
if __name__=='__main__':
    assert __debug__
    run()
