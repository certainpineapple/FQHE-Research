from gauge import *
def mixed(n,typ,e=6,k=4,q=251,ker=None):
    K=cacheK(n,e,k,q) if ker is None else ker
    X=high(n,e)
    D={}
    for (H,j),v in zip(X,K):
        if sum(y%2 for y in H)!=typ+1:continue
        t=tuple(sorted(H,key=lambda a:int(a%2!=typ)))
        a,b,c=tuple(h//2 for h in t)
        D[a,b,c]=sg(t)*v%q
        D[b,a,c]=(-sg(t)*v)%q
    return D
def laws(n=15,e=6,k=4,q=251):
    for typ in [0,1]:
        Z=mixed(n,typ,e,k,q)
        print('type',typ)
        for z in [0,1,2,3]:
            U={(i,j,k):v for (i,j,k),v in Z.items() if min(i,j,k)>=z}
            for l in range(3):
                rr=[]
                for i in range(z,z+5):
                    w=[v for t,v in U.items() if t[l]==i]
                    rr.append(rmat(np.array(w),q) if w else 0)
                print('fixed',l,'ranks',rr,end='  ')
            print()
        for key in [(2,3),(2,5),(3,4),(3,5),(0,3),(1,3)]:
            V=[Z[key+(c,)] for c in range(2,n+1) if key+(c,) in Z]
            h=rmat(np.array(V),q);L=[h]
            for d in range(4):
                V=[(y-x)%q for x,y in zip(V,V[1:])]
                L.append(rmat(np.array(V),q))
            print('ab',key,'diff c',L)
        for c in range(3):
            for steps in [(1,0,0),(0,0,1),(1,0,-1),(1,-1,0)]:
                A={(a,b,h):v for (a,b,h),v in Z.items() if min(a,b,h)>=c}
                for a,b,h in list(A.keys()):
                    if a!=b:A[b,b,h]=np.zeros_like(v if False else A[a,b,h])
                R=[rmat(np.array(list(A.values())),q)]
                for d in range(3):
                    A={t:(A[t0]-v)%q for t,v in A.items() if (t0:=tuple(a+b for a,b in zip(t,steps))) in A}
                    R.append(rmat(np.array(list(A.values())),q))
                print('lim',c,'steps',steps,R)
if __name__=='__main__':laws(*map(int,sys.argv[1:]))
