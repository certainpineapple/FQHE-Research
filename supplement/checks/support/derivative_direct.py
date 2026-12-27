"""Direct 17-electron verification of the derivative restriction.
The electronic side operates on the original z variables throughout.
"""
from functools import cache
from math import prod
from pin_check import L,top,w1,w2,ext,sign as parity
from derivative_pin import S,A0,A1,DX,ROWS,ROWS7,split,local
from readout import sign,bits,P

if not __debug__:
    raise SystemExit('Keep assertions enabled.')

MU=3
F=35
BULK=((-2,-2),(-1,-1),(-1,-2))
def original(t):
    return BULK+tuple((MU+j,a) for j,a in t)

def direct(target,cols,lower=False):
    # All determinant columns are dealt with in original z coordinates.
    # The optional spin lowering applies U_F to the completed polynomial.
    n=len(target)
    labels=sorted({r for col in cols for _,t in col for r in original(t)})
    choices={}
    for x in target:
        for m in range(1+lower):
            for i,(d,a) in enumerate(labels):
                t=x-m-d
                q=L(x-m-F,a) if a>0 else prod(t-i for i in range(-a))
                if m:q*=F+1-x
                choices[x,m,i]=[(j,t-j,q) for j in range(max(0,t-n+1),min(n-1,t)+1) if q]
    @cache
    def expansion(I,A,B,extra):
        if not I:return int(not extra)
        x=target[I.bit_count()-1]
        result=0
        for i in bits(I):
            for m in range(1+extra):
                for a,b,q in choices[x,m,i]:
                    if ((A>>a)&1) and ((B>>b)&1):
                        u,v=A^(1<<a),B^(1<<b)
                        if u>v:u,v=v,u
                        result+=q*sign(I,i)*sign(A,a)*sign(B,b)*expansion(I^(1<<i),u,v,extra-m)
        return result
    def entry(t):
        r=original(t)
        assert len(set(r))==n
        return parity(r)*expansion(sum(1<<labels.index(x) for x in r),(1<<n)-1,(1<<n)-1,int(lower))
    out=[sum(c*entry(t) for c,t in col) for col in cols]
    expansion.cache_clear()
    return out

def attach(cols):
    return [[(c,S+t) for c,t in col] for col in cols]

def compare(x,y,cols,e,spin=False):
    assert len(x)==10 and len(y)==7 and sum(y)==39+e
    target=y+tuple(F-t for t in x[::-1])
    assert tuple(sorted(set(target)))==target
    # Reversal of the ten x columns.
    a=[-u for u in direct(target,attach(cols))]
    if spin:
        lowered=-direct(target,attach([top]),lower=True)[0]
        assert a[0]==lowered
        if len(cols)==3:assert a[0]==2*a[1]+a[2]
    ranks=A1 if e else A0
    outer=direct(y,[[(1,t)] for t in ranks])
    def formula(col):
        inner=local(x,split(col,e))
        return sum(z*w for z,w in zip(inner,outer,strict=True))
    b=[formula(col) for col in cols]
    assert a==b,(x,y,a,b)
    info=[v%P for v in a]
    assert any(info)
    if e:
        # Separately recompute the term with the cross factor replaced by 1.
        no_cross=[]
        for out in A1:
            vec={}
            for coeff,t in cols[0]:
                t=S+t
                if set(out)<=set(t):
                    w=tuple(z for z in t if z not in out)
                    vec[w]=vec.get(w,0)+coeff*parity(out+w)
            no_cross.append(vec)
        uncoupled=sum(z*w for z,w in zip(local(x,no_cross),outer,strict=True))
        print('D, degree 95, direct and split',info[0],'constant part',uncoupled%P,
              'cross part',(a[0]-uncoupled)%P,flush=True)
        assert uncoupled and a[0]!=uncoupled
    else:
        print('degree',sum(x),'direct and split',info,flush=True)

def main():
    compare(ROWS[0][0],ROWS7[0],[[c] for c in w2]+[ext],0)
    compare(ROWS[1][0],ROWS7[0],[DX,[w1[0]]],0,True)
    compare(ROWS[2][12],ROWS7[0],[top],0)
    compare(ROWS[2][2],(0,1,2,5,8,10,14),[DX,[w1[0]],[w1[1]]],1,True)
    print('All direct 17-electron comparisons passed.')

if __name__=='__main__':main()
