from itertools import combinations
import csv,math
from collections import defaultdict
from pathlib import Path
import numpy as np
p=65521
def lab(k,F,t,x=0):
    if k==0:
        if t==0:yield ()
        return
    for i in range(max(x,t-(k-1)*F+(k-1)*(k-2)//2), min(F+1-k,(t-k*(k-1)//2)//k)+1):
        for b in lab(k-1,F,t-i,i+1):yield (i,)+b

def reduce_mod(rows,ncols,p=65521):
    piv={}
    for l in sorted(rows,key=lambda x:(max(x,default=-1),len(x))):
        r={k:v%p for k,v in l.items() if v%p}
        while r:
            j=max(r)
            a=r.pop(j)
            if j not in piv:
                s=-pow(a,-1,p)
                piv[j]={k:s*v%p for k,v in r.items()}
                break
            for k,v in piv[j].items():
                w=(r.get(k,0)+a*v)%p
                if w:r[k]=w
                elif k in r: del r[k]
    return len(piv)
def equation(L):
    t=90-L
    f=Path('replay/local')/f"disk_9_{t-18}.csv"
    with f.open() as inp:
        raw=list(csv.reader(inp))
    d=len(raw[0])-9
    Y={tuple(map(int,r[:9])):dict(enumerate(map(int,r[9:]))) for r in raw[1:]}
    X={u:{j+d:1} for j,u in enumerate(lab(10,17,t))}
    n=len(X)+d
    forbid=[row for b,row in Y.items() if b[-1]>=18]
    for b,row in Y.items():
        if b[-1]<18:X[b+(18,)]=row
    deriv=defaultdict(lambda:defaultdict(int))
    for b,row in X.items():
        for i,x in enumerate(b):
            if x==0 or (i and x==b[i-1]+1):continue
            r=deriv[b[:i]+(x-1,)+b[i+1:]]
            for j,v in row.items():r[j]+=x*v
    ranks=[]
    for mat in [list(deriv.values()),forbid+list(deriv.values())]:
        ranks.append((len(mat),reduce_mod(mat,n)))
    assert all(rank==n for _,rank in ranks)
    print('L,t,d,n,rank',L,t,d,n,ranks,flush=True)
if __name__=='__main__':
    for L in (1,0):equation(L)

