"""Exact integer and prime-field crosschecks for the sphere readout proof. Python 3, no packages."""
from math import comb,prod,isqrt
from itertools import combinations
from functools import lru_cache
P=1000003
def inv(a):
    return pow(a,-1,P)
def rank(mat):
    a=[row[:] for row in mat]
    n=0
    for j in range(len(a[0])):
        b=next((i for i in range(n,len(a)) if a[i][j]%P),None)
        if b is None: continue
        a[b],a[n]=a[n],a[b]
        row=a[n]
        l=inv(row[j])
        for i in range(n+1,len(a)):
            c=a[i][j]*l%P
            if c:a[i]=[(x-c*y)%P for x,y in zip(a[i],row)]
        n+=1
        if n==len(a):break
    return n
def read(k,q,m):
    r=k*(3*q+2)
    F=max(m+(k-1)*r,(k*r+2*m+k-1)//k)
    d=k*F-2*m
    x=list(range(2,2+k))
    for h in (0,1):
        c=-inv(x[h])
        a=(k-1)*r
        # Taylor expansion of the original columns before the triangular change.
        cols=[]
        for i in range(k):
            if i==h: continue
            p=x[i]
            for j in range(r):
                L=[comb(j,t)*pow(c,j-t,P)%P for t in range(j+1)]
                R=[comb(d-j,t)*pow(p,t,P)*pow((1+p*c)%P,d-j-t,P)%P
                         for t in range(min(a,d-j+1))]
                col=[sum(L[y]*R[t-y] for y in range(max(0,t-len(R)+1),min(j,t)+1))%P for t in range(a)]
                cols.append(col)
        assert rank(cols)==a
    print('two independent centers  k,q,m,F,rank:',k,q,m,F,a)
def delta(z):
    return prod((b-a) for a,b in combinations(z,2))%P
def projection(z,rows,q,d):
    # Full first-order determinant times Jastrow via a sum over all partial matchings.
    n=len(z)
    U=[[a(x)%P for x in z] for a,b in rows]
    V=[[b(x)%P for x in z] for a,b in rows]
    L=[sum(inv(x-y) for y in z if y!=x)%P for x in z]
    @lru_cache(None)
    def wk(mask):
        if not mask:return 1
        first=mask&-mask
        i=first.bit_length()-1
        rem=mask-first
        return (L[i]*wk(rem)+sum(d*pow(z[i]-z[j],-2,P)*wk(rem-(1<<j)) for j in range(n) if rem>>j&1))%P
    out={(0,0):1}
    for i in range(n):
        nxt={}
        for (cols,dv),c in out.items():
            for j in range(n):
                bit=1<<j
                if cols&bit: continue
                s=-c if (cols>>(j+1)).bit_count()%2 else c
                for b,a in [(0,U[i][j]),(bit,V[i][j])]:
                    if a:
                        key=(cols|bit,dv|b)
                        nxt[key]=(nxt.get(key,0)+s*a)%P
        out=nxt
    return sum(c*wk(dv) for (_,dv),c in out.items())*pow(delta(z),q,P)%P
def spectator(k,q,d):
    z=list(range(2,k+2))
    w=list(range(10,10+k))
    def S(x):return prod(pow(x-a,q+2,P) for a in w)%P
    def B(x):return sum(inv(x-a) for a in w)%P
    def R(a):return lambda x:(x-a)*prod(pow(x-b,q+1,P) for b in w if a!=b)%P
    zero=lambda x:0
    rows=[(lambda x,i=i:x**i+2,lambda x,i=i:3+x**(i+2)) for i in range(k)]
    rr=[(lambda x,a=a,b=b:S(x)*(a(x)-2*B(x)*b(x)),lambda x,b=b:S(x)*b(x)) for a,b in rows]
    for a in w:rr.extend([(R(a),zero),(zero,R(a))])
    v=projection(z,rows,q,d)
    target=v*prod(pow(x-y,3*q+2,P) for x in z for y in w)*pow(delta(w),4*q,P)
    target=target*prod(4*prod(pow(y-b,2*q+2,P) for b in w if b!=y) for y in w)%P
    # u=w+e, v=w+2e. Lagrange interpolation of the lowest coefficient
    # after dividing the known minimal spectator power.
    bnd=q*comb(3*k,2)+k*(q+2)*k+k*(1+2*(k-1)*(q+1))+k*(k+1)//2+3
    vals=[]
    for e in range(100,101+bnd):
        args=z+[a+j*e for a in w for j in (1,2)]
        vals.append(projection(args,rr,q,d)*pow(e,-k*(q+1),P)%P)
    a=100
    num=prod((-x)%P for x in range(a,a+len(vals)))%P
    def fac(h):return prod(range(1,h+1))%P
    got=sum(v*num*inv(-(a+j)*fac(j)*fac(bnd-j)*(-1)**(bnd-j)) for j,v in enumerate(vals))%P
    assert got==target and got
    print('full spectator determinant k,q,delta residue,measured,predicted:',k,q,d,got,target)
if __name__=='__main__':
    for q,k,m in [(2,2,1),(2,3,8),(2,4,20),(2,5,40),(2,6,33),(4,3,17)]:read(k,q,m)
    for k,q,d in [(2,2,inv(2)),(2,2,0),(2,4,-7*inv(3)%P),(3,2,-7*inv(3)%P)]:
        spectator(k,q,d)
