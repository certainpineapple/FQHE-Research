from gauge import *
def labc(h):return 'UV'[h%2]+str(h//2)
def shape(n=15,e=6,k=4,q=251):
    K=cacheK(n,e,k,q)
    X=high(n,e);G=np.array([H for H,j in X]);js=np.array([j for H,j in X])
    piv=np.argmax(K!=0,axis=0)
    def name(v):return ''.join(map(labc,v))
    for b in range(4):
        x=G[(G%2).sum(axis=1)==b]
        Z=[(H,j) for H,j in X if sum(h%2 for h in H)==b]
        A=K[(G%2).sum(axis=1)==b]
        w=(A!=0).any(axis=1)
        if b in [0,3]:w=~w
        print('colour',b,'exceptions',[name(Z[p][0]) for p in np.flatnonzero(~w)])
        if b in [0,3]:continue
        for i in range(0,9):
            t=A[(x//2).min(axis=1)>=i]
            print('min',i,'rows',len(t),'rank',rmat(t,q),'active',list(np.flatnonzero(t.any(axis=0))) if i==3 else '-',flush=True)
    ix={H:i for i,(H,j) in enumerate(X)}
    for I in [(4,6,9),(4,7,8),(6,8,11),(6,8,17),(6,8,21),(7,8,11),(7,9,10),(5,8,11),(8,10,19),(4,8,17),(3,5,10),(1,6,30),(2,5,19),(3,8,17),(4,9,19),(1,6,9)]:
        if I not in ix:continue
        y=K[ix[I]]
        print(''.join(map(labc,I)),X[ix[I]][1],[(name(G[piv[i]]),(z if z<=q//2 else z-q)) for i,z in enumerate(y) if z])
    # affine law in common variables
    for c0 in [0,1]:
        D={}
        for (H,j),v in zip(X,K):
            if sum(y%2 for y in H)!=c0+1:continue
            t=tuple(sorted(H,key=lambda a:int(a%2!=c0)))
            D[tuple(h//2 for h in t)]=sg(t)*v%q
        for lim in (0,1,2,3):
            S=[];keys=[]
            for (a,b,c),v in D.items():
                if a<lim or c<lim or a==b:continue
                g=pow(b-a,-1,q)
                v=v*g%q
                keys.append((a,b,c));S.append(v)
            T=set(tuple(x) for x in S);cs=len(set(w[2] for w in keys))
            print('triple repeated',c0,'lim',lim,'rank',rmat(np.array(S),q),'unique',len(T),'cs',cs)
            if lim>=2:
                vals=defaultdict(set)
                for h,t in zip(keys,S):vals[h[2]].add(tuple(t))
                print('by singleton',[(c,len(v)) for c,v in sorted(vals.items())])
if __name__=='__main__':shape(*map(int,sys.argv[1:]))
