"""Stable low-angular-momentum counts from edge.md, equations (1)-(3).
All arithmetic uses integers. With N, k and ell also print the sufficient tests."""
from argparse import ArgumentParser
from math import isqrt


def ceil_sqrt(a):
    return 1 + isqrt(a-1) if a else 0


def width(k, R):
    # The improved deletion estimate of edge.md, section 4.
    m = (k+2)//3 + R+1
    s = 2*k-5*m-6
    w = 2*(k-1)+m-2
    return s,w-2*(2*s//3)


def stable_counts(k, R):
    if k<0 or R<0:
        raise ValueError("k and R must be nonnegative")
    # x,y,z are 3c_0,3c_1,3c_2. Sum of squares <= 18R+6.
    limit = isqrt(18*R+6)
    first = -limit+(limit-k)%3
    theta = [0]*(R+1)
    for x in range(first,limit+1,3):
        for y in range(first,limit+1,3):
            num = x*x+y*y+(x+y)**2-6*int(k%3!=0)
            assert num>=0 and num%18==0
            if num//18<=R:
                theta[num//18]+=1
    values=theta.copy()
    for i in range(1,R+1):
        for _ in range(3):
            for t in range(i,R+1):
                values[t]+=values[t-i]
    return values


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("-R", type=int, default=8)
    parser.add_argument("-k", type=int, help="kept particle number")
    parser.add_argument("-N", type=int, help="total particle number, requires -k")
    parser.add_argument("--ell", type=int, help="length of the polar window, requires -N and -k")
    args=parser.parse_args()
    N,k,ell,R=args.N,args.k,args.ell,args.R
    if R<0 or (N is not None and (N%3 or N<9 or k is None or not 0<k<N)):
        parser.error("need R>=0 and for the finite-size test N=3n>=9, 0<k<N")
    if ell is not None and (N is None or not 0<=ell<=7*N//3-4):
        parser.error("need N and 0<=ell<=F+1")
    for j in ([k] if k is not None else range(3)):
        r=stable_counts(j,R)
        print("k mod 3",j%3,"Lz counts",r)
        print("k mod 3",j%3,"PES multiplicities",[a-b for a,b in zip(r,[0]+r)])
    if N is not None:
        s1,a=width(k,R)
        s2,b=width(N-k,R)
        maxell=7*N//3-4-b
        ok=min(s1,s2)>=0
        print("uniform sufficient threshold",15*R+43,"slacks",s1,s2,"PES",ok)
        if ok:
            print("t0",(7*k*k-15*k-6+2*int(k%3!=0))//6)
            print("sufficient ell range",a,maxell)
        if ell is not None:
            print("OES sufficient test",ok and a<=ell<=maxell)
