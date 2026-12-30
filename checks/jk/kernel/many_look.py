from bounds import *
from many_centers import localcols,points
from math import factorial
@cache
def weights(n,a):
    from flint import fmpq_mat
    m=fmpq_mat([[i**j for j in range(n+1)] for i in range(-(n//2),n//2+2)] if n%2 else [[i**j for j in range(n+1)] for i in range(-n//2,n//2+1)])
    inv=m.inv()
    return [int(factorial(n)*inv[a,i]) for i in range(n+1)]
def read(k,d,num,y=0):
    # A,A,v,v,X[0],... at center Y=y
    l=k+3;e=d-deg(k);n=4*k+d
    x=points(k-3,num)
    z=x[0]; v=x[1:]
    w=weights(n,4)
    M=[localcols(l,e,(z+t,z+t,z,z)+v+(y,)*3) for t in range(-(n//2),n-n//2+1)]
    return [sum(a*b for a,b in zip(w,C)) for C in zip(*M)]
