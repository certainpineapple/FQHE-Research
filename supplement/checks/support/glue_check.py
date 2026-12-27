"""Local arithmetic checks for exterior_glue.md and lifted_spaces.md."""
from itertools import combinations,permutations,product
from math import comb,prod
from collections import defaultdict,Counter
from random import Random

if not __debug__:
    raise SystemExit('Python assertions required.')
P=65521
def rank(rows):
    # Sparse elimination on column dictionaries
    reduced={}
    for row in rows:
        v={k:a%P for k,a in row.items() if a%P}
        while v:
            u=min(v)
            if u in reduced:
                b=v[u]
                for j,x in reduced[u].items():
                    r=(v.get(j,0)-b*x)%P
                    if r:v[j]=r
                    else:v.pop(j,None)
            else:
                b=pow(v[u],-1,P)
                reduced[u]={j:b*x%P for j,x in v.items()}
                break
    return len(reduced)

def kernel(d):
    # Free pair of degree <= d+1. Reconstruct physical coordinates of degree d.
    out=[]
    for j,a in product(range(d+2),(1,2)):
        # Scale free inputs by d. Then multiply the inverse by d*(d+1).
        w1=Counter({j:d}) if a==1 else Counter()
        w2=Counter({j+1:-1}) if a==1 else Counter({j:d})
        f=Counter()
        for e,x in w1.items():
            f[e-1,0]-=e*x
            f[e,1]+=(d-2*e)*x
            f[e+1,2]+=(d-e)*x
        for e,x in w2.items():
            f[e-1,1]-=d*e*x
            f[e,2]+=d*(d+1-e)*x
        f={k:x for k,x in f.items() if x}
        val=Counter()
        for (i,b),x in f.items():
            assert 0<=i<=d
            val[i-b]+=( (d-i)*(d-i-1), (d-i)*i, i*(i-1))[b]*x
        assert not any(val.values())
        out.append(f)
    assert rank(out)==len(out)==2*d+4
    return out

def diag_cols(A,order):
    # Linear equations on an exterior pair, sorted by powers and colors.
    for a,b in combinations(A,2):
        c=Counter()
        for u,v,sgn in [(a,b,1),(b,a,-1)]:
            for (i,x),s in u.items():
                for (j,y),t in v.items():
                    for e in range(min(i+1,order)):
                        c[x,y,i+j-e,e]+=sgn*comb(i,e)*s*t
        yield c

def pair():
    for d in [2,3,4,5,7,9,14,20]:
        K=kernel(d)
        L=[{(j,a):1}for j,a in product(range(d+2),(1,2))]
        H=list(diag_cols(K,2))
        J=list(diag_cols(L,4))
        assert len(H)==len(J)==comb(2*d+4,2)
        joint=[{**{(0,k):x for k,x in h.items()},**{(1,k):x for k,x in j.items()}} for h,j in zip(H,J)]
        r=rank(H);t=rank(J);v=rank(joint)
        assert r==t==v==len(H)-comb(max(0,2*d-4),2)
        print('d',d,'size',len(H),'raw, order-four and combined ranks',r,t,v,'nullity',len(H)-r)

def standard():
    samples=0
    for d in range(2,31):
        # Count ordered choices by last index, no raw many-body matrix.
        F=d-2; M=10*(F+4)**2+1
        K=[(j,a)for j,a in product(range(d+2),(1,2))]
        wt=lambda i,a:M*i*i+a*i
        for (i,a),(j,b) in combinations(K,2):
            if max(i,j)+4>d+1:continue
            origin=wt(i,a)+wt(j+4,b)
            alts=[wt(i+t,a)+wt(j+4-t,b)for t in range(1,5)]
            assert max(alts)<origin
        X=dict.fromkeys(K,1)
        for n in range(1,(2*F+16)//9+4):
            expected=comb(max(0,2*(F+8-4*n)),n)
            assert sum(X.values())==expected
            X={(k,b):sum(v for (j,a),v in X.items() if (k-j,b)>(4,a))for k,b in K}
            samples+=1
    print('Standard monomial dimensions checked:',samples)

def ranges():
    cases=0
    for h in range(151):
        for m in range((3*h+9)//2,(3*h+9)//2+300):
            R=(2*m-3*h-8)//17
            F=7*m-2*h-5;N=3*m-h
            assert R>=0 and 2*(m+2*R)>=3*(h+7*R)+8
            assert 2*(m+2*(R+1))<3*(h+7*(R+1))+8
            assert (N-R+2)*153-(2*(F+8)+36)*17>=203*m-58*h-336>0
            assert N-R+2>(2*F+16)//9+4
            r=R
            assert m-2-h>=r and m-2-r>=r and 3*(m-2-r)-2*h+2>r+1
            cases+=1
    print('Threshold samples for the ordinary and filled-lowest spaces:',cases)

def monomials(deg,k):
    # Monomials in the k normalized coefficients of Q, total degree <= deg.
    if not k:
        yield ();return
    for i in range(deg+1):
        for v in monomials(deg-i,k-1):yield (i,)+v

def eval_power(points,r):
    f={(0,)*r:1}
    for z,c in points:
        for _ in range(c):
            g=Counter(f)
            for i in range(r):
                for e,u in f.items():
                    key=e[:i]+(e[i]+1,)+e[i+1:]
                    g[key]+=u*pow(z,i+1,P)
            f={k:v%P for k,v in g.items() if v%P}
    return f

def symweights(X,p):
    # Elementary symmetric monomials.
    e=[1]
    for x in X:
        e.append(0)
        for j in range(len(e)-1,0,-1):e[j]=(e[j]+e[j-1]*x)%P
    return [prod(pow(t,a,P)for t,a in zip(e[1:],v))%P for v in monomials(p,len(X))]

def unpack():
    rng=Random(260039)
    for r,a,b,c,p,q in [(1,1,1,1,1,0),(1,2,2,1,1,1),(1,2,2,2,0,2),(2,2,1,1,0,1),(1,3,2,1,2,0)]:
        B=3*a+2*b+2*c
        assert a>=r and 3*a-2*(p+q)+2>r+1
        D=comb(B+r,r)*comb(p+b,b)*comb(q+c,c)
        def rows():
            for _ in range(D+5):
                X=rng.sample(range(1,P),a+b+c)
                f=eval_power([(z,3 if i<a else 2)for i,z in enumerate(X)],r)
                s=symweights(X[a:a+b],p);t=symweights(X[a+b:],q)
                yield {(i,j,k):v*w*u%P for i,v in f.items()for j,w in enumerate(s)for k,u in enumerate(t)}
        z=rank(rows())
        assert z==D
        print('Unpacking block',r,a,b,c,p,q,'rank',z)

if __name__=='__main__':
    pair();standard();ranges();unpack()

