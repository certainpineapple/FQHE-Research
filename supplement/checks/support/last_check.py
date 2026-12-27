"""Independent sparse tests of the one-electron contraction identities."""
from collections import Counter
from itertools import combinations
from math import comb
from glue_check import rank,P

if not __debug__:raise SystemExit("Keep assertions enabled.")

def test_last(m,h):
    N,F=3*m-h,7*m-2*h-5
    T=2*N-2
    E=tuple((i,l)for i in range(3)for l in range(m))
    J=list(combinations(E,h))
    df=lambda a:a[1]-a[0]
    S={j:sum(map(df,j))for j in J}
    # Pivot the colexicographically last face first to keep elimination sparse.
    idx={b:-sum(1<<(m*a[0]+a[1])for a in b) for b in J}
    rows=[]
    for I in combinations(E,h+1):
        if len({a[0]for a in I})==3:continue
        terms=[]
        for ix,a in enumerate(I):
            b=I[:ix]+I[ix+1:]
            terms.append((b,a,(-1)**ix))
        rows.append((sum(map(df,I)),terms))
    W=sorted({F//2+S[j]for j in J})
    for w in W:
        def data():
            for SI,terms in rows:
                j=w-SI
                assert 0<=j<=T
                q={}
                for b,(i,l),sign in terms:
                    t=w-S[b]
                    assert 0<=t<=F and t==j+l-i
                    # Work with the actual total holomorphic power and the
                    # two homogeneous derivatives before using the shift.
                    v,u=j+l,T+m-1-j-l
                    amp=(u*(u-1),u*v,v*(v-1))[i]
                    assert amp==((F+2-t)*(F+1-t),(F+1-t)*(t+1),(t+2)*(t+1))[i]
                    q[idx[b]]=sign*amp
                yield q
        assert rank(data())==len(J),(m,h,w)
    print('h m | rows cols | central blocks | rank per block:',h,m,'|',len(rows),len(J),'|',len(W),'|',len(J))

def spin(m,h):
    N=3*m-h
    weights=list(range(-(m-2),m-1,2))+list(range(-m,m+1,2))
    assert len(weights)==2*m
    c=[Counter({0:1})]+[Counter()for _ in range(h-3)]
    for x in weights:
        for j in reversed(range(1,h-2)):
            for y,u in c[j-1].items():c[j][x+y]+=u
    w=c[-1]
    assert sum(w.values())==comb(2*m,h-3)
    mult={t:w[t]-w[t+2]for t in w if t>=0}
    assert min(mult.values())>=0 and sum((j+1)*u for j,u in mult.items())==sum(w.values())
    d=(h-3)*(m+4-h)
    assert d-N==(h-6)*(m-h+2) and mult.get(d,0)>=1
    k=sum(max(0,j-N+1)*u for j,u in mult.items())
    assert 0<k<=comb(3*m-3,h-3)
    print('h m | dim Y | quotient | top-only spin label d-N:',h,m,'|',sum(w.values()),'|',k,'|',d-N)

def bounds():
    count=0
    for h in range(3):
        for m in range((3*h+26)//2,1000):
            F=7*m-2*h-5
            assert F//2-2*h-(h+1)*(m-1)>=0
            assert F//2+h*(m-1)+2*(h+1)<=6*m-2*h-2
            assert F//2>=h*(m+1)
            assert 2*(m+2)>=3*(h+7)+8
            count+=1
    print('Central degree windows verified:',count)

if __name__=='__main__':
    bounds()
    print('Prime:',P)
    for h in range(3):test_last((3*h+26)//2,h)
    for h in range(6,11):spin((3*h+9)//2,h)

