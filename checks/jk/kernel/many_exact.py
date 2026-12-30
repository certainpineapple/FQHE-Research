"""Integer probes. All zeroes below use actual rational ranks, not smaller ranks modulo P."""
from many_look import *
from flint import fmpq_mat
def protected(k,t,d0,refine):
    for d in range(d0,t):
        l=k+3;e=d-deg(k)
        with redirect_stdout(StringIO()):
            A=fp(l,e,2)+cap(l,e,1,3,4*k+d-t)
            B=rows(l,e,1,4*k+d-t,3)
        if refine and fmpz_mat(A).rank()<fmpz_mat(A+B).rank():
            A+= [read(k,d,i,y=i%7) for i in range(13)]
        a=fmpz_mat(A).rank();b=fmpz_mat(A+B).rank()
        print("protected",k,t,d,a,b,flush=True)
        assert a==b
def firstL(k,d,X):
    n=4*k+d
    A=[localcols(k+3,d-deg(k),(i,2*i,4*i)+X+(0,)*3) for i in range(-(n//2),n-n//2+1)]
    return fmpz_mat([weights(n,11)])*fmpz_mat(A)
def joint(k,d,X,t):
    n=d+1-3*(k-3)
    G=[]
    for j in range(n+1):
        Y=tuple(1+j*x for x in X)
        G.append((fmpq_mat(firstL(k,d,Y))/(prod(Y)**7)).tolist()[0])
    M=fmpq_mat([[j**i for i in range(n+1)] for j in range(n+1)]).inv()*fmpq_mat(G)
    l=k+3;e=d-deg(k)
    with redirect_stdout(StringIO()):
        A=fp(l,e,2)+rows(l,e,1,'D')
    a=fmpz_mat(A).rank()
    b=fmpq_mat(A+[M.tolist()[t]]).rank()
    print("L and free",k,d,t,a,b,flush=True)
    assert a==b
def run():
    for k,t,d,extra in [(7,21,19,0),(6,14,12,0),(5,8,6,0),(4,4,2,0),(6,16,12,1),(5,10,6,1)]:
        protected(k,t,d,extra)
    for k,d,x,t in [(7,19,(1,1,2,2),4),(8,28,(1,1,2,2,4),10),(9,38,(1,1,2,2,4,7),16)]:
        joint(k,d,x,t)
if __name__=='__main__':
    assert __debug__
    run()
