"""Characteristic-zero certificate for the exceptional n=4,...,7 cases.
The rows below separate the electronic Z sectors by Paper II B.33--B.41.
All CF inputs, including ordinary, are included at once for the upper bound.
"""
from rational import *
from penalty import sector,CHANNELS,clear
from extra import E
from itertools import product
from collections import defaultdict
import random
def spin0(n,L):
    # C = wedge^2 of V_{n-1}+V_{n+1}, plus two single-pole branches, plus double.
    return (int(1<=L<=n)+int(0<=L<=n and (n-L)%2==0)+int(0<=L<=n-2 and (n-2-L)%2==0)
            +int(2<=L<=n-2)+int(1<=L<=n-3)+int(0<=L<=n-4 and (n-4-L)%2==0))

def norm(a,b):
    return tuple(sorted(zip(a,b),reverse=True))
@cache
def e4(n,L):
    k=n-2
    marks=[a for a in product(range(3),repeat=k) if sum(a)==4]
    polys=[b for b in product(range(3),repeat=k) if sum(b)==k-L]
    labels={norm(a,b) for a in marks for b in polys}
    ix={v:j for j,v in enumerate(sorted(labels))}
    N=len(ix)
    rows=[]
    # translation, total derivative at all centers.
    for a in marks:
        if a!=tuple(sorted(a,reverse=True)):continue
        eq=defaultdict(lambda:[0]*N)
        for b in polys:
            for i,t in enumerate(b):
                if t:
                    h=b[:i]+(t-1,)+b[i+1:]
                    eq[h][ix[norm(a,b)]]+=t
        rows+=list(eq.values())
    # b_1=...=1 on three sites, sum of all fourth labels zero. gamma=10/7.
    if k>=3:
        for b in polys:
            coeff=[0]*N
            for i in range(k):
                a=tuple(int(z<3)+int(z==i) for z in range(k))
                coeff[ix[norm(a,b)]]+=10 if i<3 else 7
            rows.append(coeff)
    # Merge 2+0 -> 1+1, after dividing by gamma^(number of doubles).
    for a in marks:
        if a[:2]!=(2,0):continue
        eq=defaultdict(lambda:[0]*N)
        for b in polys:
            t=(b[0]+b[1],)+b[2:]
            eq[t][ix[norm(a,b)]]+=1
            eq[t][ix[norm((1,1)+a[2:],b)]]-=1
        rows+=list(eq.values())
    K=nullrows(fmpz_mat(rows) if rows else fmpz_mat(0,N))
    needed=E.get((n,L),0)-int((n,L)==(6,0))
    assert K.shape[0]==needed,(n,L,K.shape,needed)
    return marks,polys,ix,K

def residual4(n,L,w,x):
    # interpolate each variable with k-1 nodes, skipping any center holding two labels.
    k=n-2
    marks,polys,ix,K=e4(n,L)
    d=[prod(w[i]-w[j] for j in range(k) if j!=i) for i in range(k)]
    gamma=fmpq(10,7)
    val={}
    for a in marks:
        V=np.zeros(len(K),object)
        for b in polys:
            V+=K[:,ix[norm(a,b)]]*prod(z**t for z,t in zip(w,b))
        val[a]=V*(gamma**a.count(2))*prod(z**t for z,t in zip(d,a))
    @cache
    def interp(a):
        h=sum(a)
        if h==4:return val[a]
        nodes=[i for i in range(k) if a[i]<2][:k-1]
        assert len(nodes)==k-1
        V=np.zeros(len(K),object)
        for i in nodes:
            l=prod(fmpq(x[h]-w[j],w[i]-w[j]) for j in nodes if i!=j)
            V+=interp(a[:i]+(a[i]+1,)+a[i+1:])*l
        return V
    return prim(integral(interp((0,)*k))[0])

def coords(n,L):
    rng=random.Random(103+n*10+L)
    def get(b):
        k=n-b//2
        R=rng.sample(list(range(1,k+b+7)),k+b)
        return R[:k],R[k:]
    a=spin0(n,L)
    rows=[get(2) for i in range(a)]
    R=[]
    E6=int((n,L)==(6,0))
    while len(R)<E[n,L]-E6:
        w,x=get(4)
        v=residual4(n,L,w,x)
        if fmpz_mat(R+[v]).rank()>len(R):
            rows.append((w,x));R.append(v)
    if E6:rows.append(get(6))
    return rows
def small(n,L,save=True):
    t=monotonic()
    s=Spin(n,L,low=0)
    checks=[sector(s,k) for k in CHANNELS]
    T=np.vstack(checks)
    num_low=sum(l<2 for l in s.joints)
    assert not T[:,:num_low].any()
    M=matrix(T)
    r=M.rank()
    R=coords(n,L)
    P=np.array([prim(directZ(s,w,x)) for w,x in R],object)
    low=matrix(P[:,:num_low]).rank()
    a=spin0(n,L)
    def rank(A):return matrix(np.vstack([T,A])).rank()-r
    initial=rank(P[:a])
    assert initial==a,(n,L,'paired',initial,a)
    total=rank(P)
    assert low==int(1<=L<=n)+int(L<=n and (n-L)%2==0)+int(L<=n-2 and (n-L)%2==0)
    print('n L',n,L,'inputs',s.size,'low marked',num_low,'rank T',r,'A',initial,'E',E[n,L],
          'C',low,'Z1',total,'Z',a+E[n,L],'time',round(monotonic()-t,2),flush=True)
    if save:
        import json
        data={'n':n,'L':L,'input_multiplicities':s.mult,'rank_T':r,'dim_C':low,'dim_A':a,'dim_Z1':total,
              'dim_Z':a+E[n,L],'ordered_probes':R}
        Path('cert').mkdir(exist_ok=True)
        Path('cert',f'small_{n}_{L}.json').write_text(json.dumps(data,indent=1),encoding='utf8')
    clear()
    return total
if __name__=='__main__':
    for n,L in sorted(E):
        small(n,L)
