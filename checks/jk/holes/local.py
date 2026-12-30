"""Check six-, seven- and eight-particle contacts in the symmetric quotient.
All polynomials use t (3 + normalized derivative parameter), u (probe) and s.
No files from the project are needed here.
"""
import sympy as sp
if not __debug__:
    raise ValueError("Enable assertions.")

t, s, u, z, x, y = sp.symbols("t s u z x y")
d = y-x
I = sp.Matrix([-8, u, 4*u])
J = sp.Matrix([12*(u-4), -u*(u-5), 20*u])
pair = sp.Matrix([[t*t, 12*t-8, 2-t], [t+s, 12, -1]])
def zero(a):
    return not sp.cancel(a)

def six(a, b, answer):
    # Rows D,1,zD,z,z^2D and a+bD. Pair centres -1,+1.
    A = sp.Matrix([0, 1, 0, z, 0, a])
    B = sp.Matrix([1, 0, z, 0, z*z, b])
    U = A+(4-u)/2*B.diff(z)
    X = A+4*z*B/(z*z-1)
    v = []
    mat = []
    for r, q in [(0,2),(0,3),(2,3)]:
        def h(l, m):
            return sp.Matrix.hstack(
                *(col.subs(z,w) for w in (-1,1) for col in (U,B)),
                l.subs(z,r),m.subs(z,q)).det(method="domain-ge")
        e = q-r
        v.append(sp.expand(e*h(X,X)+h(X,B)-h(B,X)-(4-u)*h(B,B)/e))
        mat.append([(r*r-1)*(q*q-1), 4*e*e, e*e*r*q])
    sol = (sp.Matrix(mat).inv()*sp.Matrix(v)).applyfunc(sp.factor)
    assert all(zero(a) for a in sol-answer)
    assert zero((pair[0,:]*sol)[0].subs(t,u))
    print("6 last A,B",a,b,"samples",v,"(C,A,B)",list(sol))

six(z**2, 0, I)
six(0, z**3, J)
assert zero((pair[0,:]*I)[0]-8*t*(u-t))
assert zero((pair[0,:]*(6*I-J))[0]+4*u*(3*t-2)*(t-u))

# Leading six-body contact of an eight-body polynomial.
# After extracting x^6 y^6, use the basis a,b below for the two residual rows.
def outer(left,right):
    def ordered(l,r):
        A,B = (sp.sympify(f).subs(z,x) for f in l)
        C,D = (sp.sympify(f).subs(z,y) for f in r)
        return (A+B*(6/x-1/d))*(C+D*(6/y+1/d))+(u-3)*B*D/d**2
    return sp.cancel(d*(ordered(left,right)-ordered(right,left)))

a,b = x**2*y**2*d**2, x**3*y**3
r2, d3, r3, d4 = (z**2,0), (0,z**3), (z**3,0), (0,z**4)
for l,r,f in [(d3,r3,6*a-2*b),(r2,r3,a),(d3,d4,42*a-(4-u)*b),(r2,d4,7*a+2*b)]:
    assert zero(outer(l,r)-f)

cols7,cols8 = [],[]
for val in [sp.Integer(4),sp.Rational(7,2)]:
    m = pair*(6*I-J)
    cols7.append(m.subs(u,val))
    for block in [m.col_join(-2*pair*I), (7*m).col_join(pair*(-(4-u)*I-2*J))]:
        cols8.append(block.subs(u,val))
for N,cols in [(7,cols7),(8,cols8)]:
    M = sp.Matrix.hstack(*cols)
    det = sp.factor(M.det(method="domain-ge"))
    print("N=",N,"det =",det)
    p = sp.simplify(det/((3*t-2)*(3*s-2)))
    if N==8:
        p = sp.cancel(p/(2*s*t-s-t))
    assert p.is_Rational and p
print("PASS")
