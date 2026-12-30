"""Upper bound on 10-variable translation-invariant symmetric polynomials after triple vanishing."""
from localspace import *
from random import Random
def monom(W,d):
    if not W:
        if d==0:yield ()
        return
    w=W[0]
    for x in range(d//w+1):
        for t in monom(W[1:],d-x*w):yield (x,)+t
def test(a):
    b=10-2*a
    W=tuple(range(2,a+1))+tuple(range(1,b+1))
    d=50-4*comb(a,2)-2*comb(b,2)-2*a*b
    L=list(monom(W,d))
    print('layer',a,'degree',d,'init',len(L))
    if d<0:return 0
    rng=Random(191)
    V=[]
    for k,s in [(6,14),(7,21),(8,29),(9,39)]:
        for r in range(a+1):
            t=k-2*r
            if not 0<=t<=b:continue
            h=s-4*comb(r,2)-2*comb(t,2)-2*r*t
            if h<=0:continue
            for _ in range(1+len(L)//2):
                u=rng.sample(range(1,prime),a+b)
                # Interpolate quotient on roots with r centers and t singles shrinking to 0.
                vals=[]
                for l in range(d+1):
                    z=[x*(l if i<r or a<=i<a+t else 1) for i,x in enumerate(u)]
                    z=[a*x-sum(z[:a]) for x in z]
                    U=[sum(x**j for x in z[:a]) if i<a-1 else sum(x**j for x in z[a:]) for i,j in enumerate(W)]
                    vals.append([prod(pow(x,m,prime) for x,m in zip(U,M))%prime for M in L])
                A=nmod_mat([[l**j%prime for j in range(d+1)] for l in range(d+1)],prime).inv()*nmod_mat(vals,prime)
                V+=[[int(x) for x in R] for R in A.tolist()[:h]]
            print(' shrink',r,t,h,'dim <=',len(L)-rank(fmpz_mat(V)))
    return len(L)-rank(fmpz_mat(V))
if __name__=='__main__':print('bound',sum(test(a) for a in range(5,0,-1)))
