"""Integer proof of T3,T4 for both moving two-hole operators.
Interpolation uses a weighted lower set in A_i,B_i, 0<=F<=k+2,
and a triangle in i,j. The A,B and W factors carrying free high powers
remain independent, even when they overlap the low coefficients.
"""
from opgen import *
from time import monotonic
def lowergrid(M,n=8):
    if n:
        d=(8-n)//2+1
        for i in range(M//d+1):
            for y in lowergrid(M-d*i,n-1):yield (i,)+y
    else:yield ()
def polgrid(r):
    for a in lowergrid(r):
        yield (1,)+a[::2]+(0,)*4,(1,)+a[1::2]+(0,)*4
@cache
def expansions(kmax):
    out=[]
    for i in range(kmax+1):
        for j in range(kmax+1-i):
            for t in [0,1]:
                for b in [0,1]:
                    d=i+9;e=j+10
                    stamp=t,b,d,e
                    states=[]
                    for I,y,h,v in gen(t,b,d,e):
                        f,p=dec(h)
                        for r in range(kmax+1):
                            for a in range(r+1):
                                g=v*comb(f+p+a,a)*comb(y+r-a,r-a)
                                values=[]
                                for c in (0,1):
                                    C=(1 if c else -1) if p else (f+a+1 if c else 1-f-a)
                                    F=int(not p and not c)
                                    values.append((f+a+c,y+r-a,g*C,g*F))
                                states.append((I,r,tuple(values)))
                    out.append((stamp,states))
    return out
def check(k,short=0,verbose=True):
    start=monotonic()
    rmax=hval(k)+1-compact(k+1)
    # four variable shifts in the k=4 case, and two in the k=3 case
    grid=[]
    for i in range(rmax+4):
        for j in range(rmax+4-i):
            for t in (0,1):
                for b in (0,1):
                    d=i+9;e=j+10
                    stamp=t,b,d,e
                    T=defaultdict(list)
                    for I,y,h,v in gen(t,b,d,e):
                        f,p=dec(h)
                        for r in range(rmax+1):
                            for a in range(r+1):
                                g=v*comb(f+p+a,a)*comb(y+r-a,r-a)
                                for c in (0,1):
                                    C=(1 if c else -1) if p else (f+a+1 if c else 1-f-a)
                                    F=int(not p and not c)
                                    T[I,r,c].append((f+a+c,y+r-a,g*C,g*F))
                    grid.append((stamp,T))
    pols=list(polgrid(rmax))
    nt=0
    for m,(A,B) in enumerate(pols):
        for F in range(k+3):
            for ha in range(k+3):
                R=red_Q(k,ha,A,B,F)
                parts0=defaultdict(list)
                for I,Y in R.items():
                    for (off,c,w,r),v in Y.items():
                        if v:parts0[I,r,c].append((off,w,v))
                if not parts0:continue
                for stamp,T in grid:
                    Y=defaultdict(int)
                    for key,V in parts0.items():
                        c=key[2]
                        if key not in T:continue
                        for h,j,x,y in T[key]:
                            z=x+F*y
                            if z:
                                for off,w,v in V:
                                    Y[c,h-off,j-w]+=v*z
                    assert not any(Y.values()),(k,A,B,F,ha,stamp,tidy(Y))
                    nt+=1
            red_Q.cache_clear()
        if verbose and (m%5==0 or m+1==len(pols)):
            print('k',k,'coeff grid',m+1,'/',len(pols),'effective checks',nt,'t',round(monotonic()-start,2),flush=True)
        if short and m+1>=short:return
    return [k,rmax,len(pols),k+3,len(grid),nt]
if __name__=='__main__':
    if len(sys.argv)>1:check(*map(int,sys.argv[1:]))
    else:
        out=[check(k) for k in [3,4]]
        Path('cert/op_checks.json').write_text(json.dumps(out),encoding='utf8')
