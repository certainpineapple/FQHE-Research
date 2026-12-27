"""Whole-sphere counts from the local Hilbert numerators. No third-party packages.
Each K[j] is a list of coefficients in ascending powers, with K[0]=[1].
Pass any such sequence to sphere(K,d), d=F-k+1. See poles.md for thresholds.
"""
from functools import cache
from argparse import ArgumentParser
from counts import block_rank, M, min_degree
from pathlib import Path
import json


def trim(a):
    while len(a)>1 and not a[-1]:
        a.pop()
    return a


def multiply(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j]+=x*y
    return trim(c)


def add(a,b,sign=1):
    c=list(a)+[0]*max(0,len(b)-len(a))
    for i,t in enumerate(b):
        c[i]+=sign*t
    return trim(c)


def prod(factors):
    a=[1]
    for b in factors:
        a=multiply(a,b)
    return a


def factor(j):
    return [1]+[0]*(j-1)+[-1]


@cache
def gaussian(n,j):
    if j in (0,n):
        return (1,)
    return tuple(add(gaussian(n-1,j), [0]*(n-j)+list(gaussian(n-1,j-1))))


def sphere(K,d):
    """Exact Laurent-polynomial computation of poles.md (2)."""
    k=len(K)-1
    if d<0 or not k:
        raise ValueError("need k>=1 and d>=0")
    data=[list(c) for c in K]
    for a in data:
        if sum(a)!=1:
            raise ValueError("a nonzero ideal must have numerator value 1 at y=1")
    shifts=[b*d+b*(b+1)//2-len(data[b])+1 for b in range(k+1)]
    offset=min(shifts)
    out=[0]
    for b in range(k+1):
        base=prod([gaussian(k,b),data[k-b],data[b][::-1]])
        out=add(out,[0]*(shifts[b]-offset)+base,(-1)**b)
    for b in range(1,k+1):
        for i in range(b,len(out)):
            out[i]+=out[i-b]
        if any(out[-b:]):
            raise ArithmeticError("numerator is not divisible by P_k")
        out=out[:-b] or [0]
    if any(out[:-offset]) or any(out[-offset+k*d+1:]):
        raise ArithmeticError("formula outside the stable range or bad Hilbert numerators")
    out=out[-offset:]+[0]*(k*d+1+offset-len(out))
    if out!=out[::-1] or any(v<0 for v in out):
        raise ArithmeticError("check stability and input")
    return out


def small():
    """D_j/Delta_j (j=0..6) from the independent local theorems."""
    K=[[1] for _ in range(4)]
    K.append(add([1],prod(factor(i) for i in range(2,5)),-1))
    # (1-y) * (P_5^{-1} - H5) = (1-y)^{-1} - y + y^4 + y^5
    K.append(add([1],prod([[1,1],*[factor(i) for i in range(3,6)],
                         add([1],multiply(factor(1),[0,-1,0,0,1,1]))]),-1))
    # (1-y) * (P_6^{-1} - H6) = floor(m/2)+2 at m>=8, plus two
    # at 10, one at 11. Values below 8 are the free centered counts.
    initial=[1,0,1,1,2,2,4,3]
    rest=[initial[i]-i//2-2 for i in range(8)]+[0,0,2,1]
    C=add([1],multiply(factor(2),add([1],multiply(factor(1),rest))))
    K.append(add([1],prod([C,[1,1,1],*[factor(i) for i in range(4,7)]]),-1))
    return K


def catalog():
    K=json.loads(Path(__file__).with_name("local_K.json").read_text(encoding="utf8"))
    assert K[:7]==small()
    return K

def threshold(k,cap=False):
    if k<=6:
        return ([0,0,1,2,3,9,12] if cap else [0,0,2,4,7,10,12])[k]
    if cap:return 6*(k-1)-1
    return 6*(k-1)**2-2*min_degree(k-1)

def weights(k,F,cap=False):
    K=catalog()
    if k<1 or k>=len(K) or F<threshold(k,cap):
        raise ValueError("outside the proven range")
    return sphere(K[:k+1],F-k+1)

def verify():
    K=small()
    for k in range(1,7):
        f0=[0,0,2,4,7,10,12][k]
        for F in range(f0,f0+21):
            d=F-k+1
            vec=sphere(K[:k+1],d)
            target=[block_rank(k,t+M(k),"pes",F+1) for t in range(k*d+1)]
            assert target==vec,(k,F,target,vec)
        print("all weights agree, k",k,"F",f0,"through",f0+20,"K",K[k],flush=True)
    K=catalog()
    for k in range(7,len(K)):
        for F in (threshold(k,True),threshold(k),84*k+37):
            vals=weights(k,F,cap=True)
            assert len(vals)==k*(F-k+1)+1
            assert all(a<=b for a,b in zip(vals,vals[1:len(vals)//2+1]))
            assert next(i+M(k) for i,v in enumerate(vals) if v)==min_degree(k)
            assert 0<sum(vals)<sum(gaussian(F+1,k)) if F<90 else sum(vals)>0
            print('checked k',k,'F',F,'total rank',sum(vals),flush=True)


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("-k",type=int,choices=range(1,len(catalog())))
    choice=parser.add_mutually_exclusive_group()
    choice.add_argument("--flux",type=int,help="F for C, or for W if --cap")
    choice.add_argument("-N",type=int,help="closed shell N=3n, requires n>=12k+6")
    parser.add_argument("--cap",action="store_true",help="count W only")
    parser.add_argument("-t",type=int,help="one total power instead of a list")
    parser.add_argument("--table",action="store_true",help="CSV with t, twice Lz, rank, SU(2) multiplicity")
    args=parser.parse_args()
    if not vars(args)["k"] and args.flux is None and args.N is None:
        verify()
    else:
        k=args.k
        if k is None:parser.error("need -k")
        if args.N is not None:
            if args.cap or args.N%3 or args.N//3<12*k+6:
                parser.error("use -N without --cap, N=3n with n>=12k+6")
            F=7*(args.N//3)-5
        else:F=args.flux
        if F is None or F<threshold(k,args.cap):
            parser.error(f"need -N or --flux>={threshold(k,args.cap)}")
        vec=weights(k,F,args.cap)
        if args.table:print("t,2Lz,rank,multiplicity_at_L_equals_Lz")
        else:print("pure PES" if args.N is not None else ("W" if args.cap else "C"),
                   "k",k,"F",F,"first t",M(k),"total",sum(vec))
        if args.t is None and not args.table:print("ranks",vec)
        else:
            for i,t in enumerate(range(M(k),M(k)+len(vec))):
                if args.t is not None and args.t!=t:continue
                two=k*F-2*t
                mult=(vec[i]-(vec[i-1] if i else 0)) if two>=0 else ""
                if args.table:print(t,two,vec[i],mult,sep=",")
                else:print("t",t,"2Lz",two,"rank",vec[i],"multiplicity at L=Lz",mult)
            if args.t is not None and not M(k)<=args.t<M(k)+len(vec):
                print(args.t,k*F-2*args.t,0,0,sep=",")
