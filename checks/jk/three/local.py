"""Independent local checks without importing external code. python -B -X utf8 local.py ."""
from itertools import combinations,product
import sympy as sp
from math import prod,comb
from collections import Counter
a,b=sp.symbols('a b')
c=(1-a)*(1-2*b)
v=(1-a)**2*(1-4*b)+2*b*(b-a*a)
chi=sp.expand(2*(2-a)*c-v)
F=2*a*a*b+6*a*b-4*a-b*b-7*b+4
K=2*a*a*b+4*a*b-3*a-b*b-5*b+3
T=[(-2,2),(-1,1),(-1,2),(0,0),(0,1),(0,2)]
def test(labels, fused, x=None, pair=False):
    def E(t,z,d=0):
        return sp.Matrix([[ (g+r)*z**(g+r-1) if t==r and d and g+r else
                              z**(g+r) if t==r and not d else 0 for g,r in labels]])
    R=[]
    for z,h in fused:
        if h==2:R.extend([E(2,z),2*c*E(1,z)+v*E(2,z,1)])
        if h==3:R.extend([E(2,z),E(1,z),2*chi*E(2,z,1)])
    allsites=fused+([(0,2)] if pair else [])+([(x,1)] if x is not None else [])
    V=prod((w-z)**(i*j) for (z,i),(w,j) in combinations(allsites,2))
    # For all probes used with B there is at most one derivative label left.
    # Cross rows at spectator x cannot rescue the ordinary pair with no derivative.
    S=[] if x is None else [E(0,x)]
    def det(U):return sp.Matrix.vstack(*(R+U+S)).det(method='domain-ge')
    if not pair:return V*det([])
    assert sum(r>0 for h,r in labels)<=len(R)+1
    s=-sum(sp.Rational(i,z) for z,i in fused)-(sp.Rational(1,x) if x is not None else 0)
    L=2*E(1,0)+4*s*E(2,0)+(1-a)*E(2,0,1)
    return V*(det([E(0,0),L])+(1-a)*det([E(2,0),E(0,0,1)]))
def check(r,q):
    assert sp.expand(r-q)==0,(sp.factor(r),sp.factor(q))
    print(sp.factor(r))
check(test(T,[(0,3),(1,2)],2),-32*c*chi)
check(test(T,[(1,2),(2,2)],pair=True),384*c*F)
for u,w in [(1,2),(2,1)]:
    p=[test(T+[(1,i)],[(u,3),(w,2)],pair=True) for i in range(3)]
    check(p[0],0)
    check((3*v*p[1]-2*c*p[2])/((u-w)**9*u**6*w**4),-16*c*chi*(F*u*u+2*K*u*w))
for i,j,x in [(1,2,3),(1,2,4)]:
    z=test(T+[(1,0)],[(i,2),(j,2)],x,True)
    check(z/((i-j)**6*i**4*j**4*(i-x)**2*(j-x)**2),4*c*x*x*(2*F*x*(i+j)+(a+3)*c*i*j))
d=Counter(sum(t) for t in combinations(range(17),6))
print('N=9 M=26',d[26],d[25],d[26]-d[25])
assert (d[26],d[25])==(44,35)
# Check the entire residual arithmetic on symbolic weights; n is not truncated.
n,l,r,t,j,q=sp.symbols('n l r t j q')
m=l+r;D=4*n-4;h=n+1-m;e=2*j-2*h+r+2*t;s=3*n-2*l-3*r-3*t-4*q-2*j
weights=[2*D+4,3*D+2,3*D,4*D-6,2*D,D]
contacts=sp.Matrix([[6,9,9,12,4,2],[9,14,13,17,7,3],[9,13,14,17,8,4],[12,17,17,22,11,5],[4,7,8,11,4,2],[2,3,4,5,2,2]])
margins=sp.Matrix(weights)-contacts*sp.Matrix([l,r,t,q,j,s])+contacts.diagonal().T
assert [sp.expand(z) for z in margins-sp.Matrix([2*h-r-3*t-4*q,3*h+1-2*r-4*t-j-5*q,2-2*t-m-q,n-2*m-2*t-2*q-j,2*n-4-r-2*t-3*q,e+3*q])]==[0]*6
A,U,_,_,B,S=[sp.expand(z.subs(q,0)) for z in margins]
s=s.subs(q,0)
assert sp.expand(2*B-4*l-3*r-3*(j-2)-s-(n-2-2*m-j-t))==0
A,U,B,S,s,e=[z.subs(t,0) for z in (A,U,B,S,s,e)]
assert sp.expand(A+B-2*(l-1)-4*(j-1)-s-2*r-(2-n-e))==0
A-=j;B-=2*(j-1)+l
assert sp.expand(U+B-l-s-(j-1)-(1-l-e))==0
assert sp.expand(U-j+B-r-s+r+e)==0
B-=2*r
assert sp.expand(A+B+e-(l-1)-(s-1)-(j-1)-(1-n))==0
assert sp.expand(A+B-s+1+(3*r+e)/2)==0
print('3/13 all contact and leftover identities')
x=sp.Symbol('x')
for A,B,orientation in [((1+x)/4,(1-x)/4,1),((1+x)/4,(1-x*x)/4,1),(x/4,x/4,-1),(x/2,sp.Integer(0),1)]:
    P=[f.subs({a:A,b:B}) for f in (c,chi,F,K,a+3)]
    Q=orientation*(P[2].diff(x)*P[1]-P[2]*P[1].diff(x))
    for f in P+[Q]:assert f.subs(x,0)>0 and not sp.Poly(f,x).count_roots(0,1)
    print('arc',A,B,sp.factor(P[2]/P[1]),sp.factor(Q))
# Eq 64 decay, q and U_i bounds.
w=sp.Symbol('w')
for i,u,vv in [(10,49,62),(9,38,49),(8,28,38),(7,19,28),(6,13,20),(9,39,50),(8,29,39),(6,14,21),(5,7,13),(4,2,7),(5,8,14),(4,3,8),(3,-1,3),(2,-1,1),(1,-2,-1)]:
    G=sp.expand((vv+1-u)*(3*w-i)-i*(4*w-4)+2*u)
    assert G.subs(w,4)>0 and G.diff(w)>=0
print('3/7 U_i bounds all w>=4')
print('3/7 matrix of color powers det',sp.Matrix([[2+int(i==z)+21*int(z>0) for z in range(3)] for i in range(3)]).det())


# E1:ratio at a=b=0. The edge becomes exp(sum S_i x_i), all joint derivatives now factor.
labels=sorted(L for L in combinations([(h,t) for h in range(-2,2) for t in range(3) if h+t>=0],6) if sum(h for h,t in L)==-3)
assert len(labels)==9
z,hx=sp.symbols('z hx')
def reader(T):
    pts=[sp.Integer(0),hx,z]
    S=[3/(u-1)+sum(1/(u-p) for p in pts if p!=u) for u in pts]
    mat=[[int(t==2) for g,t in T],[int(t==1) for g,t in T],[6*(g+t)*int(t==2) for g,t in T]]
    mat.extend([[u**(g+t)*r**t for g,t in T] for u,r in zip(pts,S)])
    factor=prod((v-u) for u,v in combinations(pts,2))*prod((v-1)**3 for v in pts)
    return factor*sp.Matrix(mat).det(method='domain-ge')
p=sp.factor(sp.cancel(reader(labels[3])-reader(labels[0])).subs(hx,0))
print('literal C_1 B_0 W at a=b=0',p)
assert sp.expand(p+z**2*(z-1)**3*(18+72*z))==0
print('raw coefficients x^6,x^5',sp.expand(p).coeff(z,6),sp.expand(p).coeff(z,5))
