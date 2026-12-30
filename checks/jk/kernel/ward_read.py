"""Distinguish the two singular images inside the common singlet kernel by a physical terminal row."""
from joint_singlet import *
from math import factorial,gcd
@cache
def r(l,e,k):return vec(l,e,2 if k=='D' else 1,True),vec(l,e,2 if k=='D' else 1,False)
def amp(typ,s,w,b):
    # s=n-3. w is the ten-variable opponent detector
    D=7*s+7
    c=10*D-100
    X=fmpz_mat(1,9)
    for j in range(5):
        X+=w*b*(24//factorial(j))*prod(range(c+2+j,c+6))
        if j==4:break
        b=lin(10,4-j,-1,typ,2)*b
        R,M=r(10,3-j,typ)
        w=w*(R-(D-8)*M)
    return X
def mul(e,d):
    L=labels(10,e)
    I={T:i for i,T in enumerate(labels(10,e+d))}
    A=fmpz_mat(len(I),len(L))
    for j,T in enumerate(L):
        for w,x in rise(T,d).items():A[I[w],j]=x
    return A
def rec(typ,d):
    B=fmpz_mat(261,9)
    for i in range(14-d+1):
        for j in range(5-i):
            e=14-d-i
            B+=(-1)**(i+j)*mul(4-i,i)*mul(4-i-j,j)*lin(11,e,4-i-j,typ,2)*lin(12,1,e,typ,2)
    return B
def run():
    H=t(12,1,1)
    Q=joint(9,2,0)
    V=Q*(t(12,1,2)+4*block(9,1,False)*H)
    W=Q*block(9,1,True)*H
    U=t(12,1,0)
    L=stack(U,V-W)
    for i,typ in enumerate('DJ'):
        A=cuts(stack(U,-W))[i]
        B=cuts(stack(0*U,V))[i]
        I=pivots((A+B).transpose())
        assert len(I)==8
        print(typ,'8 rows',I)
        A=sub(A,I);B=sub(B,I)
        w=lin(7,0,0,typ,2)*lin(8,0,0,typ,2)*lin(9,1,0,typ,2)*lin(10,4,1,typ,2)
        for d in range(12,10,-1):
            e=14-d
            b=rec(typ,d)
            v=[int(stack(A+s*B,amp(typ,s,w,b)).det()) for s in range(1,15)]
            a=diff(v)
            assert a[-1]==0
            den=gcd(*a)
            print(typ,'read',d,22-d,'primitive', [x//(den or 1) for x in a])
            if a[0]!=0:
                for u in range(20):
                    if a[0] and all(x*a[0]>=0 for x in a):
                        print('nonzero for every n>=4. constant sign from',u+4)
                        break
                    if not a[0]:break
                    a=[x+y for x,y in zip(a,a[1:])]+[a[-1]]
                if a[0] and all(x*a[0]>=0 for x in a):break
        else:assert False
if __name__=='__main__':run()
