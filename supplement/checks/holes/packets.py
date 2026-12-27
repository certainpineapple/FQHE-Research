"""Finite selection of leading color columns for the regular-field relations."""
from itertools import product,combinations
from math import comb
from functools import lru_cache
P=65521
def cost(a):
    k=sum(a);return k*(k-1)+sum((t*(t-1))//2-i*t for i,t in enumerate(a))
def order(a):return (a[1]+2*a[2],a[1])
def letters(a):
    return tuple((p-i,i)for i,n in enumerate(a)for p in range(n))
def allwords(k,degree):
    for i in range(k+1):
        for j in range(k-i+1):
            a=i,j,k-i-j;d=degree-cost(a)
            if d<0:continue
            def tail(n,w):
                if n==len(W):
                    if w==0:yield ()
                    return
                t,r=W[n]
                for j in range(w+1):
                    for u in tail(n+1,w-j):
                        if u and u[0][1]==r and t+j>=u[0][0]:continue
                        yield ((t+j,r),)+u
            W=letters(a)
            for u in tail(0,d):yield a,u
def targets(k,t,lo=0):
    if not k:
        if t==0:yield ()
        return
    for j in range(lo,(t-k*(k-1)//2)//k+1):
        for rem in targets(k-1,t-j,j+1):yield (j,)+rem
def coefficient(b,op):
    n=len(b)
    choices=[[(1<<i,1<<p,1<<q,i,p,q,(1,x+1,(x+1)*(x+2))[r])
            for i,(d,r)in enumerate(op) for p in range(n)if 0<=(q:=x-d-p)<n]for x in b]
    @lru_cache(None)
    def step(A,B,C):
        if B>C:return step(A,C,B)
        if A==(1<<n)-1:return 1
        s=0
        for i,p,q,I,U,V,w in choices[A.bit_count()]:
            if A&i or B&p or C&q:continue
            parity=((A>>I).bit_count()+(B>>U).bit_count()+(C>>V).bit_count())%2
            s+=w*(-1)**parity*step(A+i,B+p,C+q)
        return s%P
    v=step(0,0,0);step.cache_clear()
    return v
def prove(a):
 k=sum(a);t=cost(a)
 cols=[u for x,u in allwords(k,t)if order(x)<order(a)]+[letters(a)]
 piv=[];indices=[]
 for b in targets(k,t):
    if any(sum(b[:l])<s for l,s in enumerate([0,0,1,3,8,16,26,39,54,71]) if l<=k):continue
    row=[coefficient(b,u)for u in cols]
    for j,v in piv:
        row=[(x-row[j]*t)%P for x,t in zip(row,v)]
    j=next((i for i,u in enumerate(row)if u),-1)
    if j>=0:
        piv.append((j,[x*pow(row[j],-1,P)%P for x in row]))
        indices.append(b)
        if len(piv)==len(cols):break
 print(a,t,len(cols),len(piv),indices,flush=True)
 return len(piv)==len(cols)
if __name__=='__main__':
 for a in [(1,0,0),(1,1,0),(1,1,1),(2,0,1),(1,1,2),(1,2,1),(1,2,2),(1,1,3),(1,2,3),(1,3,3),(1,2,4),(1,3,4),(1,1,4),(1,4,4),(0,3,4),(1,4,3),(1,2,5),(1,3,5)]:
  assert prove(a)

