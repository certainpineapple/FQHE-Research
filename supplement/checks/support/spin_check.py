"""Checks on the maximum-spin h-hole proof. Python standard library, exact.
All checks here are supplementary. No ranks in this file replace proofs.
"""
from itertools import combinations
from math import comb, factorial, prod
from charged_check import det, multiply

if not __debug__:
    raise SystemExit("Enable assertions")


def power(a, n):
    v = [1]
    for _ in range(n):
        v = multiply(a, v)
    return v


def maximal_wedge():
    counts = [0, 0, 0]
    for m, h in [(4, 1), (5, 2), (6, 3), (8, 4), (9, 5), (10, 6)]:
        D = h*(m+2-h)
        du = prod(factorial(i) for i in range(h))
        occ = set()
        for holes in combinations(range(m+2), h):
            s = sum(holes)-comb(h, 2)
            occ.add(s)
            a = [[comb(t,i) for t in holes] for i in range(h)]
            q = prod(j-i for i,j in combinations(holes,2))
            assert det(a)*du == q and q != 0
            counts[0] += 1
        assert sorted(occ) == list(range(D+1))
        for x in (list(range(2,2+m-h)), [(-1)**i*(i+3) for i in range(m-h)]):
            V = prod(j-i for i,j in combinations(x,2))
            assert V
            G = [1]
            for y in x:
                G = multiply(G,[1,y])
            exp = [(-1)**j*V*v for j,v in enumerate(power(G,h))]+[0]*(2*h)
            # Direct full array of functionals e_{0,s-2}^*,
            # including zeros for negative indices.
            coeff = [0]*(D+1)
            vals = [[y**i for i in range(m)] for y in x]
            for idx in combinations(range(m+2),h):
                T = [[int(i+2==t) for i in range(m)] for t in idx]
                w = det([[comb(t,i) for t in idx] for i in range(h)])
                coeff[D-sum(idx)+comb(h,2)] += w*det(vals+T)
            assert exp == coeff
            counts[1] += D+1
            # Direct derivative evaluations, not the factored expression.
            for p in (0,-2,1,7):
                deriv = [[comb(i+2,j)*p**(i+2-j) if i+2>=j else 0
                          for i in range(m)] for j in range(h)]
                assert det(vals+deriv) == sum(v*p**(D-l) for l,v in enumerate(exp))
                counts[2] += 1
    print('maximal exterior coefficients / weight components / evaluations', *counts)


def intervals():
    configs = endpoints = derivative = 0
    for h in range(1,8):
        for k in range(1,5):
            m = max(12*k+2*h+6, 3*k*(h+1)+1)
            w, tau = m-h-3*k+1, h*(3*k-1)
            b, S = m-h-2*k, h*(m+2-h)
            assert w-tau-1 == m-3*k*(h+1) > 0
            for a in range(k+1):
                configs += 1
                c, d = 2*k-a, m-h-a
                assert d == b+c
                delta = w-k
                assert b-k+1 == delta+k and 2*(2*m+k)-delta>=k
                assert 7*m-2*h-2*k-a > (h-1)*((a+2)//2)
                # Positive coefficients expose every occupied degree exactly.
                G0 = [1+2*i for i in range(a+1)]
                H = [3+i for i in range(c+1)]
                B0 = [5+i for i in range(k)]
                B1 = [2+3*i for i in range(k)]
                B = B0+[0]*(w-k)+B1
                assert len(B)==b+1
                Y = multiply(H,B)
                A = power(multiply(G0,Y), h)
                assert len(A)==S-2*h+1
                # Derivative in Y is taken directly before band selection.
                U = multiply(power(G0,h),power(Y,h-1))
                for i in range(h):
                    left, right = i*w+tau, (i+1)*w
                    assert A[left] and A[right] and not any(A[left+1:right])
                    endpoints += 2
                    J = multiply(power(H,h-1),multiply(power(B0,h-1-i),power(B1,i)))
                    scale = comb(h-1,i)
                    assert J[0] and scale
                    for ell in sorted({left+1, right-1}):
                        assert 0 <= ell <= S
                        direct = []
                        for s in range(h*a+1):
                            dy = ell-i*w-s
                            assert 0 <= dy <= d
                            j = ell-dy
                            Bcoef = U[j] if j < len(U) else 0
                            assert Bcoef % scale == 0
                            z = Bcoef//scale
                            z -= sum(J[r]*direct[s-r] for r in range(1,min(len(J),s+1)))
                            assert z % J[0] == 0
                            direct.append(z//J[0])
                            derivative += 1
                        assert direct == power(G0,h)
    print("boundary configurations / excluded endpoints / recovered coefficients",
          configs, endpoints, derivative)


if __name__ == '__main__':
    maximal_wedge()
    intervals()
    print("All checks passed.")

