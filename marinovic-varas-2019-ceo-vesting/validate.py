import mpmath as mp
import numpy as np
from scipy.integrate import quad
import vesting_bounds as vb
from math import exp, pi, sqrt, log, log1p
mp.mp.dps=55
r=mp.mpf('.1'); s=2; A=mp.mpf('.4'); k=A-r; tau=5; z=mp.mpf(5)/28
H=-mp.expm1(-A*tau)/A; D=-mp.expm1(-(A+k)*tau)/(A+k)
def I(a,t):
    return -mp.expm1(-a*t)/a
def Q(u):
    return mp.erfc(u/mp.sqrt(2))/2
def g(u):
    return mp.exp(-u*u/2)/mp.sqrt(2*mp.pi)
for (b,n,q,d),row in zip(vb.CASES,vb.results()):
    q,d=mp.mpf(str(q)),mp.mpf(str(d));delta=mp.mpf(tau)/n;M=H*mp.exp(r*delta)
    lam=q/(b*M+d)
    # Update the total remaining mass and integral of the squared residual kernel.
    V=mp.mpf(0); left=mp.mpf(0)
    cost=lam*z
    for i in range(1,n+1):
        t=(i-1)*delta
        w=mp.exp(-r*(t+delta))*(1-mp.exp(-r*delta) if i<n else 1)
        left+=I(A,delta)*mp.exp(-A*t)
        V+=I(2*A,delta)*mp.exp(-2*A*t)
        sd=mp.sqrt(V)*M/(s*left)
        cost+=w*( -lam*(sd*g(d/sd)-d*Q(d/sd))+(mp.log(mp.mpf('.75'))+mp.mpf('.25'))*(4*lam*sd)**2+mp.log(1-q)*Q(1/(4*lam*sd)))
        V*=(1-M*w/left)**2
        left-=M*w
    assert abs(left)<mp.mpf('1e-48')
    x=(b*H-mp.sqrt((b*H)**2-4*D/s**2))/2
    upper=(s*s*x*x/(2*D)-mp.log((b*H-z)/(b*H-x)))/r
    assert abs(float(cost/r)-row[1])<1e-13 and abs(float(upper)-row[2])<1e-13
    # Independent check by integrating the distribution of the log ratio.
    x=float(x);p=row[-1]; a=x/float(D)
    def u(t):
        v=s*s*(b*b*t+a*a*(-np.expm1(-.6*t))/.6-2*b*a*(-np.expm1(-.3*t))/.3)
        shift=log(p/(1-p))-.5*s*s*(b*b*t-a*a*(-np.expm1(-.6*t))/.6)
        return quad(lambda z:np.logaddexp(0,shift+sqrt(max(v,0))*z)*exp(-z*z/2)/sqrt(2*pi),-13,13,epsabs=1e-14,epsrel=1e-10)[0]
    def integrate():
        # Time measured in b^2 t to keep the rapid early variation.
        top=min(5*b*b,200)
        return quad(lambda t:exp(-.1*t/(b*b))*u(t/(b*b))/(b*b),0,top,epsabs=5e-13,epsrel=2e-9,points=[x for x in (1,5,15,30,60) if x<top])[0]+10*exp(-.5)*u(5)
    actual=float(upper)-integrate()
    assert float(cost/r)<actual<float(upper)
    print(b,mp.nstr(cost/r,11),mp.nstr(upper,11),actual, 'pass')

