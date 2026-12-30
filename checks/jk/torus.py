"""Optional exact consistency checks for the torus formulas in VI.

Run with Python and SymPy. No numerical wave functions are
used. Pairs in this check are fused using the pole rules preceding J.26.
"""
from itertools import combinations
import sympy as s
u,v,x,y,t,h=s.symbols("u v x y t h")
pts=(u,u,v,v,x,y)
l=y-x
q1=(x-u)*(y-u); q2=(x-v)*(y-v); Q=q1*q2
den=(v-u)**6*Q**2
table={(1,1):(-8*Q,-4*t*Q),(2,1):(2*t*q2*l**2,2*t*(-2*Q+q2*l**2)),(1,2):(2*t*q1*l**2,2*t*(-2*Q+q1*l**2)),(2,2):(0,t*t*(v-u)**2*l**2)}
# Enumerate all assignments to the six labeled positions at fixed j.
for j in (3,4):
    hits={key:0 for key in table}
    for elems in combinations(range(6),j):
        B=set(elems)
        how=(len(B&{0,1}),len(B&{2,3}))
        if min(how)==0: continue
        # Each BB pair contributes t and each mixed pair contributes one.
        coef=t**(sum(how)-2)
        for a,b in combinations(range(6),2):
            if pts[a]==pts[b]: continue
            if (a in B)==(b in B): coef *= (pts[b]-pts[a])**2
            elif b in B: coef *= pts[b]-pts[a]
            else: coef *= pts[a]-pts[b]
        # Sum the singleton and matching terms of the remaining two sites.
        rem=B & {4,5}
        W=lambda i: sum((-1 if k in B else 1)/(pts[i]-pts[k]) for k in range(6) if i!=k)
        single=s.prod(W(i) for i in rem)
        if len(rem)==2: single+=(1+t)/l**2
        hits[how]+=s.factor(coef*single/den)
    for key,lhs in hits.items():
        assert s.cancel(lhs-table[key][j-3])==0,(j,key)
    C,A,B=(-8,t,4*t) if j==3 else (-12*t,t+t*t,4*t)
    assert s.cancel(sum(hits.values())-C*Q-l*l*(A*(v-u)**2+B*(x-(u+v)/2)*(y-(u+v)/2)))==0
    row=lambda z:s.expand(z*z*C+(12*z-8)*A+(2-z)*B)
    assert row(t)==0
    if j==3: assert s.expand(row(h)-8*h*(t-h))==0
    print('J.24-J.28, all split orientations, j =',j,'verified')
# Degree count. The squared variables below stand for sums of squares.
p,n,a,j,u2,w2,y2,R,L,Y=s.symbols("p n a j u2 w2 y2 R L Y")
ell=n-a-j; v=2*a-j
K=lambda x,y:x*x+y*y+p*(x+y)**2
initial=3*n*(3*u2+2*w2+y2)+(p-1)*(3*R+2*L+Y)**2
removed=14*(j*u2-R*R)+6*(ell*w2-L*L)+2*(v*y2-Y*Y)+9*(ell*u2+j*w2-2*R*L)+4*(v*u2+j*y2-2*R*Y)+3*(v*w2+ell*y2-2*L*Y)
assert s.expand(initial-removed-((a-j)*(u2-y2)+K(L+2*R,L+R+Y)))==0
print('J.6 full quadratic form verified')
print('J.35 verified')
