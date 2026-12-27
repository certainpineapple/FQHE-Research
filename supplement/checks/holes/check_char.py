import sympy as s
x=s.Symbol('x')
H=[x,(1+x+2*x**2)/(1-x),(2+2*x+5*x**2+3*x**3+2*x**4+x**5+x**6)/(1-x)/(1-x*x)+(x**3+x**4)/(1-x),(1+5*x+6*x**2+10*x**3+11*x**4+10*x**5+6*x**6+6*x**7+3*x**8+3*x**9+x**10+x**11+x**13)/(1-x)/(1-x**2)/(1-x**3)+(x**3+2*x**4+3*x**5+x**7+x**9)/(1-x)**2+(x**4+2*x**5+2*x**6+x**7)/(1-x)]
from spin import branches
Y=s.Symbol('Y')
def symbolic(h):
    # z^{2 L_*} times a polynomial in x=z^-2 and Y=x^m
    w=lambda a:a-1
    out=0
    for a in range(h+1):
        b=h-a
        out+=Y**b*x**(b-w(h)+w(a)-w(b))*H[a]*H[b].subs(x,1/x)
    return s.cancel(out)
def rhs(h):
    u=branches(h,24);v=branches(h,25)
    ans=0
    for a,b in zip(u,v,strict=True):
        mult=a.copies
        n0=25*h-2*(h-1)-a.top
        slope=h+a.top-b.top
        assert n0%2==slope%2==0
        term=mult*x**((n0-24*slope)//2)*Y**(slope//2)
        for (n,i),(q,j)in zip(a.factors,b.factors,strict=True):
            assert n==q
            for k in range(1,n+1):term*= (1-Y**(j-i)*x**(i-24*(j-i)+k))/(1-x**k)
        ans+=term
    return s.cancel(ans)
def plog():
    G=[(-1)**i*x**(i-1)*h for i,h in enumerate(H)]
    D=[0];u=[0]
    for i,h in enumerate(G[1:],1):
        a=s.cancel(i*h-sum(D[j]*G[i-j]for j in range(1,i)))
        D.append(a)
        b=s.cancel((1-x)*(a-sum(j*u[j].subs(x,x**(i//j))/(1-x**(i//j))for j in range(1,i)if i%j==0))/i)
        print('order',i,'Euler exponent polynomial',-b,flush=True)
        u.append(b)
    assert u[1:]==[-1-x-2*x**2,-x**2,-x**2-x**4+x**5-x**6-2*x**7-2*x**8]
if __name__=='__main__':
    for h in (2,3):
        assert s.cancel(rhs(h)-symbolic(h))==0
        print('angular identity h',h,'passed with m symbolic')
    plog()

