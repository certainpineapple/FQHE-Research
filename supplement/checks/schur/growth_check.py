"""Certify the spectral point and the logarithmic growth coefficient with rationals."""
from blocks import Q, relative_block, green, interval
if not __debug__: raise RuntimeError("Use normal Python without -O.")


def run():
    H,_,_=relative_block(4,6)
    lo=Q(292240020026,10**13)
    hi=Q(292240020027,10**13)
    Z,den=H.numer_denom()
    for i in range(H.nrows()):
        for j in range(H.nrows()): Z[i,j]*=-lo.q
        Z[i,i]+=lo.p*den
    pol=Z.charpoly()
    assert all(c>0 for c in pol.coeffs())
    # All eigenvalues are real. No nonnegative root of det(tI+const*(H-lo I)).
    val=green(4,-hi)[0]
    assert val<0
    print('minimum visible pole bracket',lo,hi)
    print('certificate: shifted characteristic coefficients all positive, count',
          len(pol.coeffs()),'upper resolvent strictly negative')
    w=Q(8,87)
    n=22
    L=sum(w**i/i for i in range(1,n+1))
    rem=w**(n+1)/((n+1)*(1-w))
    low=(1-hi)/(L+rem)
    high=(1-lo)/L
    assert Q(100639987464,10**10)<low<high<Q(100639987465,10**10)
    print('gamma bounds',interval(low,14),interval(high,14))


if __name__=='__main__':
    run()
