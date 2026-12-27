"""All-size T3..T6 identities of B_{0;1,n}. Independent F and arbitrary
right-colour roots. Evaluate using fmpz_mpoly, with only J interpolated."""
from topzero import *
from lowmoment import tn,trans
from flint import fmpz_mpoly_ctx
import json
def low_j2(k):
    # All ordinary shifts before translation are nonnegative. Extra x
    # supplied by a spectator row has degree u, cross terms have |lam|.
    nrows=0
    d=hval(k)-2*(k-1)+2
    for T in combinations(range(1,2*d+3),k-1):
        slack=d-sft(T)
        if slack<0: continue
        for u in range(slack+1):
            for lam in parts(slack-u,2*k,slack-u):
                assert not sum(c*tn(k,2,u+sft(T)-sft(N),N,lam)
                      for N,c in trans(T,max(max(q) for q in CHANNELS[k])).items())
                nrows+=1
    return nrows
def reduced(k):
    b=hval(k)-compact(k+1)
    tab=[test(k,z) for z in range(11,12+b)]
    keys=sorted(set().union(*map(set,tab)))
    out=[]
    for key in keys:
        H,L,v=key
        assert sft(H)+sum(L)+v==hval(k)-2*(k-1)
        out.append((H,L,v,tuple(T.get(key,0) for T in tab)))
    return out,b
def verify(k,show=True):
    t=monotonic()
    Z,b=reduced(k)
    print('k',k,'pairs',len(Z),'b',b,'factors t',round(monotonic()-t,2),flush=True)
    ctx=fmpz_mpoly_ctx.get(['F']+[f'{c}{i}' for c in 'ab' for i in range(1,b+1)])
    g=ctx.gens()
    F=g[0];z=F*0;o=z+1
    A=(o,)+tuple(g[1:b+1]);B=(o,)+tuple(g[b+1:])
    # normalized A(x)=prod(1-x/w_i). -x(AB)'/(AB)=sum p_d x**d.
    W=[sum((A[i]*B[d-i] for i in range(d+1)),z) for d in range(b+1)]
    power=[z]
    for d in range(1,b+1):
        power.append(-d*W[d]-sum((power[d-i]*W[i] for i in range(1,d)),z))
    @cache
    def dist(T):
        if not T:return o
        a=T[0]
        return power[a]*dist(T[1:])-sum((dist(tuple(sorted((a+x,)+T[1:i]+T[i+1:],reverse=True))) for i,x in enumerate(T) if i),z)
    @cache
    def mono(T):
        v=dist(T);s=prod(fac(d) for d in Counter(T).values())
        h=v//s
        assert h*s==v
        return h
    records=[]
    for a in range(k+2):
        c=k+1-a
        s0=comb(a,2)+comb(c,2)-c
        if s0>hval(k):continue
        orbs=[(d,f) for f,count in ((0,a),(1,c)) for d in range(count)]
        orbs.sort(key=lambda p:p[0]-p[1])
        @cache
        def el(h,i):
            d,t=dec(h)
            j,f=orbs[i];r=d+f-j
            if r<0 or r>b:return z
            return B[r]*(1 if t else d+1) if f else A[r]*(-1 if t else F+1-d)
        @cache
        def det(H):
            if not H:return o
            # Expand the column with the highest original shift.
            return sum(((-1)**(len(H)-1+i)*x*det(H[:i]+H[i+1:]) for i,h in enumerate(H) if (x:=el(h,len(H)-1))),z)
        count=0
        T=defaultdict(lambda:[z]*(b+1))
        for H,L,v,jets in Z:
            if sft(H)<s0:continue
            h=det(H)
            if not h:continue
            count+=1
            C=h*mono(L)
            for i,x in enumerate(jets):
                if x:T[v][i]=T[v][i]+C*x
        for v,R in T.items():
            for i,P in enumerate(R):
                assert not P,(k,a,v,i,list(P.to_dict().items())[:6])
        records.append([a,count,len(T)])
        if show:print(' k',k,'a',a,'keys',count,'scalars',len(T),'time',round(monotonic()-t,1),flush=True)
        det.cache_clear();el.cache_clear()
    data={'k':k,'b':b,'J_values':list(range(11,12+b)),'terms':len(Z),'by_colour':records,'low_j2':low_j2(k)}
    Path('cert',f'top_zero_{k}.json').write_text(json.dumps(data,indent=1),encoding='utf8')
    return data
if __name__=='__main__':
    for k in list(map(int,sys.argv[1:])) or [3,4,5,6]:verify(k)
