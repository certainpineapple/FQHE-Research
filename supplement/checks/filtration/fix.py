from law import *
def gauge(n,e,K,typ,q=251):
    # rows of a gauge family in mixed sector. UUV has parameter S, VVU parameter S+1
    X=high(n,e)
    row={}
    S=2*n-1-e+typ
    for i,(H,j) in enumerate(X):
        if sum(h%2 for h in H)!=typ+1:continue
        G=tuple(sorted(H,key=lambda t:int(t%2!=typ)))
        a,b,c=[t//2 for t in G]
        v=np.zeros(n,np.int64)
        v[a:b]=[(S+2*t-3*(a+b-1+c))*sg(G) for t in range(a,b)]
        row[i]=v%q
    return row
def fix(n,e,K,q=251,debug=False):
    X=high(n,e)
    rc=K.copy()
    allgauges=[]
    for typ in (0,1):
        g=gauge(n,e,K,typ,q)
        M=np.zeros((len(K),n),np.int64)
        for j,v in g.items():M[j]=v
        allgauges.append(M)
        U=Stream(n,q);ids=[]
        for key in (lambda a,b,c,j:min(a,b,c)>=2,lambda a,b,c,j:a>=1 and c>=2,
                    lambda a,b,c,j:b>=3 and c>=3 and j>=3,
                    lambda a,b,c,j:a>=1 and c>=1,lambda a,b,c,j:a>=1,lambda a,b,c,j:True):
            ok=[]
            for i in g:
                H,j=X[i]
                a,b,c=tuple(t//2 for t in sorted(H,key=lambda z:z%2!=typ))
                if key(a,b,c,j):ok.append(i)
            ok.sort(key=lambda i:(-X[i][1],X[i][0]))
            before=U.rank;first=U.processed
            U.add(M[ok])
            ids.extend(ok[i-first] for i in U.ids[before:])
            if debug:print('type',typ,'rank',U.rank,'residual rank',rmat(np.column_stack([M[ok],K[ok]]),q)-U.rank)
        G=matrix(M[ids],q);C=matrix(K[ids],q)
        if len(ids)==n:W=np.array((G.inv()*C).tolist(),np.int64)
        else:
            W=np.zeros((n,K.shape[1]),np.int64)
            W[U.pivots]=np.array((matrix(M[ids][:,U.pivots],q).inv()*C).tolist(),np.int64)
        rc=(rc-M@W)%q
    return rc,np.column_stack(allgauges)
def classify(n,e=6,q=251,debug=1):
    K=cacheK(n,e,4,q)
    U,G=fix(n,e,K,q,debug)
    X=high(n,e)
    print('class n',n,'K',rmat(K,q),'gauge',rmat(G,q),'both',rmat(np.column_stack([K,G]),q),'after',rmat(U,q),flush=True)
    for f in range(4):
        S=defaultdict(list)
        for ((H,j),u) in zip(X,U):
            if not u.any() or sum(t%2 for t in H)!=f:continue
            if f in (0,3):
                a,b,c=[t//2 for t in H];S[a,b].append((c,j,u))
            else:
                a,b,c=[t//2 for t in sorted(H,key=lambda x:x%2!=f-1)]
                S[('a'+str(a) if a<3 else 'big'),('b'+str(b) if b<3 else 'big'),('c'+str(c) if c<3 else 'big')].append(((a,b,c),j,u))
        for h,T in S.items():
            V=np.array([t[2] for t in T])
            print(f,h,len(T),rmat(V,q),T[0][0],T[-1][0],sorted(set(j for c,j,v in T))[:7])
    return U,G
if __name__=='__main__':classify(15)
