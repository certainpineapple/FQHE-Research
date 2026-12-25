"""Exact checks for the two-shell Jain cusp calculation. Python 3.10+, SymPy.
Run: python verify_jain_cusp.py
No data files are used. Keep assertions enabled. No network or file writes.
Amplitudes refer to ordinary monomials with labelled coordinates.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import prod
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O.")


def geometry():
    X, p, t = sp.symbols("X p t")
    col6 = sp.Matrix([0, X**2, 8 - 12*X])
    col8 = sp.Matrix([X**2, -4*X**2, 32*X - 16])
    L = (col8.cross(col6)/X**2).applyfunc(sp.cancel)
    print("normal in A,B,C =", list(L))
    assert L.dot(col6).expand() == L.dot(col8).expand() == 0
    # A,B,C in terms of labelled coefficients A00, A01, A11
    change = sp.Matrix([[1,0,0],[p+1,1,0],[-4*(p+1),p+1,1]])
    result = (p**2 * change.T * L.subs(X,3+1/p)).applyfunc(sp.factor)
    print("p^2 normal in A11,A01,A00 =",list(result)[::-1])
    assert list(result.subs(p,2))[::-1]==[49,283,-20]
    assert list(result.subs(p,1))[::-1]==[16,72,0]
    assert sp.expand(L.subs(X,t).dot(sp.Matrix([1,-X-2,12]))-(12*t-8)*(t-X))==0
    f5=sp.Matrix([-4*X**2,12*X**2,32-80*X])
    assert sp.expand(L.subs(X,Q(7,2)).dot(f5))==248*X**2-980*X+392
    assert sp.Matrix.hstack(col6.subs(X,4),col6.subs(X,Q(7,2)),col8.subs(X,Q(7,2))).det()!=0
    # Work with one common physical embedding (p fixed) and vary X.
    for n in range(3,45):
        d=(n+1)//2
        cols=[X**2*(t-X)*(-X-2)**j*(12*t-8) for j in range(d-2)]
        a=sp.Integer((-2)**(n-4)*(n-3)) if n>=4 else 0
        b=sp.Integer((-2)**(n-3)*(n-2))
        c=sp.Integer((-2)**(n-2))*(2*n*X-4)
        last=L.subs(X,t).dot(sp.Matrix([a*X**2,b*X**2,c]))
        assert last.subs(X,0) == -4*(-2)**(n-2)*t**2
        cols.append(last)
        for f in cols:
            assert sp.expand(f.subs(X,t))==0 and sp.degree(f,X)<=d
            assert sp.expand((2*sp.diff(f,X)+n*f).subs(X,0))==0
        # Rank over Q at the 2/5 value, using the cusp adapted monomial rows.
        at_p2=[sp.expand(f.subs(t,Q(7,2))) for f in cols]
        m=sp.Matrix([[f.coeff(X,j) for j in [0]+list(range(2,d+1))] for f in at_p2])
        assert m.rank()==d-1
    print("Hyperplanes: symbolic pullbacks checked through N=88, and rational ranks at p=2")
    return {i:tuple(int(x) for x in result.subs(p,i)) for i in range(1,5)}


def label(p,i,j):
    return (0,p-1,2*p+i,3*p+1-i,4*p+1+j,5*p+2-j)


def row_monomial(powers, rows, q):
    """Exact determinant acting on q Vandermondes by a permutation DP.
    row=(shift,constant,slope) sends z^a to (constant+slope*a)z^(a+shift).
    No fusion amplitudes, root assumptions or transfer matrices are used here.
    """
    N=len(rows)
    init=tuple(range(N))
    @lru_cache(None)
    def step(available, perms):
        if not available:
            return 1
        m=powers[N-len(available)]
        total=0
        for i,r in enumerate(available):
            shift,const,slope=rows[r]
            e=m-shift
            w=const+slope*e
            if not w or e<sum(a[0] for a in perms) or e>sum(a[-1] for a in perms):
                continue
            newrows=available[:i]+available[i+1:]
            def assign(k,remain,sign,left):
                if k==q-1:
                    a=perms[k]
                    if remain not in a: return 0
                    h=a.index(remain)
                    nxt=tuple(sorted(left+(a[:h]+a[h+1:],)))
                    return (-1)**(sign+h)*step(newrows,nxt)
                v=0
                lo=remain-sum(a[-1] for a in perms[k+1:])
                hi=remain-sum(a[0] for a in perms[k+1:])
                for h,x in enumerate(perms[k]):
                    if x<lo:continue
                    if x>hi:break
                    a=perms[k]
                    v+=assign(k+1,remain-x,sign+h,left+(a[:h]+a[h+1:],))
                return v
            total+=w*assign(0,e,i,())
        return total
    value=step(init,(init,)*q)
    step.cache_clear()
    return value


def local_check(normals):
    for p in normals:
        base=[(-1,0,1),(0,1,0),(0,0,1),(1,1,0),(1,0,1)]
        vectors=[]
        for last in ((2,1,0),(2,0,1)):
            w=[row_monomial(label(p,i,j),base+[last],p)
               for i,j in product(range(2),repeat=2)]
            assert w[2]==-(p+5)*w[0]
            vectors.append((w[0],w[1],w[3]))
        a,b=vectors
        cross=sp.Matrix(a).cross(sp.Matrix(b))
        assert any(cross) and not any(cross.cross(sp.Matrix(normals[p])))
        print("local derivatives p =",p," raw (A00,A01,A11) =",vectors,
              " primitive normal =",tuple(cross/sp.gcd_list(list(cross))))


def direct_word_check():
    """Sphere projection with the original two sets of spinor derivatives."""
    for n,q in [(3,1),(3,2),(3,3),(4,1),(4,2),(5,1),(5,2),(6,2),(7,2)]:
        N=2*n
        M=(N-1)*q+n-2
        rows=[(j,M+1-j,-1) for j in range(n)]+[(j-1,j,1) for j in range(n)]
        r=n-2
        def raw(bits):
            m=[0,q-1]
            for j,s in enumerate(bits,1):
                k=(2*q+1)*j-1
                m.extend([k+s,k+q+1-s])
            m.extend([M-q+1,M])
            return row_monomial(m,rows,q)
        coeffs={b:raw(b) for b in product(range(2),repeat=r)}
        scale=coeffs[(0,)*r]
        assert scale
        X=3+Q(1,q)
        values={}
        for word in product("RD",repeat=r):
            value=sum(c*prod(1 if b else q+1 for ch,b in zip(word,bits) if ch=="D")
                      for bits,c in coeffs.items()
                      if all(not b or ch=="D" for ch,b in zip(word,bits)))
            wordstr=''.join(word)
            expected=Q(1)
            if 'R' not in word:
                expected=(-2)**r*(2*n*X-4)/X**2
            else:
                intervals=wordstr.split("R")
                for i,block in enumerate(intervals):
                    k=len(block)
                    expected*=(-2)**k*((1+k) if i in (0,len(intervals)-1) else (1+k*X/2))
            assert Q(value,scale)==expected,(n,q,word,Q(value,scale),expected)
            values[wordstr]=Q(value,scale)
        if n>=4:
            for suffix in product("RD",repeat=r-2):
                end=''.join(suffix)
                a,b,e,c=[values[k+end] for k in ("RR","RD","DR","DD")]
                assert e==-4*a and 16*(X-1)*a+(12*X-8)*b+X**2*c==0
                if n==5:
                    f=X**2*(40*a+34*b+Q(49,4)*c)
                    target=34*(Q(7,2)-X)*X**2 if end=='R' else 248*X**2-980*X+392
                    assert f==target
        print(f"spinor determinant N={N}, q={q}: all {2**r} words agree")


def sparse_rank(rows):
    """Rational row elimination with a sparse pivot heuristic."""
    piv={}
    for row in sorted(rows,key=len):
        a={k:Q(v) for k,v in row.items() if v}
        while a:
            pos=min(a)
            factor=a[pos]
            if pos not in piv:
                piv[pos]={k:v/factor for k,v in a.items()}
                break
            for k,v in piv[pos].items():
                t=a.get(k,0)-factor*v
                if t: a[k]=t
                else: a.pop(k,None)
    return len(piv)


def highest_weight(N,M,p,normal):
    """All total-spin highest weights; no trial wave functions.
    In the boson case monomial symmetric functions use labelled coefficients.
    """
    boson=p%2
    groups=defaultdict(list)
    bounds=[(2,p-1),(3,3*p-1),(4,6*p),(5,10*p+1)]
    enum=combinations_with_replacement if boson else combinations
    for m in enum(range(M+1),N):
        if 2*sum(m)>N*M or any(sum(m[:k])<b for k,b in bounds if k<=N):continue
        groups[sum(m)].append(m)
    s=15*p+3
    test=dict(zip((label(p,0,0),label(p,0,1),label(p,1,1)),normal))
    answer=[{}, {}, {}]
    for degree,labels in groups.items():
        derivative=defaultdict(dict)
        low=[]
        direction=defaultdict(dict)
        for j,m in enumerate(labels):
            for i,a in enumerate(m):
                if not a or (i and (m[i-1]==a or (not boson and m[i-1]==a-1))):continue
                w=m[:i]+(a-1,)+m[i+1:]
                derivative[w][j]=a*(1+m.count(a-1) if boson else 1)
            if N>=6:
                if sum(m[:6])<s:low.append({j:1})
                if m[:6] in test:direction[m[6:]][j]=test[m[:6]]
        equations=list(derivative.values())
        for i,extra in enumerate([[],low,list(direction.values())]):
            if extra or i==0:
                equations.extend(extra)
                dim=len(labels)-sparse_rank(equations)
            if not dim: break
            answer[i][N*M-2*degree]=dim
    return answer


def check_nulls(normals):
    for p in (1,2):
        for n in (2,3,4):
            for delta in (-1,0):
                N=2*n
                M=p*(N-1)+n-2+delta
                result=highest_weight(N,M,p,normals[p])
                print(f"p={p} N={N} flux={M} highest weights by 2L:",result,flush=True)
                d=(n+1)//2
                assert result==([{}, {}, {}] if delta<0 else [{0:d},{0:d},{0:1}])


if __name__=="__main__":
    coefficients=geometry()
    local_check(coefficients)
    direct_word_check()
    check_nulls(coefficients)
    print("All checks passed.")

