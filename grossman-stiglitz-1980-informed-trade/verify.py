"""Deterministic checks for the Grossman-Stiglitz note. Run python verify.py.
Uses numpy and scipy. No external data or random draws.
Fix the price experiment delta, then find sigma and lambda jointly. All
computed points have the SAME cost (log 2) and risk aversion a=1, b=1.
"""
from pathlib import Path
import csv
import math
import numpy as np
from scipy.special import expit, ndtri
from scipy.optimize import brentq
from numpy.polynomial.legendre import leggauss

ROOT = Path(__file__).resolve().parent
TARGET = 0.5
def normal_rule(n, extra=()):
    nodes, weights = leggauss(n)
    cuts = sorted({-11., 11., *np.arange(-10., 10.1, 0.5), *(x for x in extra if abs(x)<11.)})
    a,b = np.array(cuts[:-1])[:,None],np.array(cuts[1:])[:,None]
    x = ((b+a)/2+(b-a)/2*nodes).ravel()
    w = ((b-a)/2*weights).ravel()*np.exp(-x*x/2)/math.sqrt(2*math.pi)
    assert abs(w.sum()-1)<2e-14
    return x,w

def fixed(mean, low, high):
    for _ in range(64):
        mid = (low+high)/2
        mask = mean(mid)>mid
        low,high = np.where(mask,mid,low),np.where(mask,high,mid)
    return (low+high)/2

def economy(d, kind, n):
    """Return conditional loss and trade integrals. m: conditional mean of X,
    v: conditional variance within the true prior mixture component.
    Residual r=m-U is computed without subtracting nearly equal numbers.
    """
    if kind=='binary':
        # Theta=-1,+1 equally likely. Symmetry permits integration at -1.
        gap=2/d
        # Refine around both the learning and the utility transitions.
        m,w=normal_rule(n,[x+s for x in (-gap/2,0.) for s in np.arange(-1.,1.01,.0625)])
        v=np.zeros_like(m)
        wrong=lambda u:expit(-gap**2/2-gap*m-2*u)
        mean=lambda u:m+gap*wrong(u)
        u=fixed(mean,m,m+gap)
        r=-gap*wrong(u)
    else:
        # P(Theta=0)=p. Otherwise Theta~N(0,1). X~N(0,1) independently.
        p=float(kind)
        sd=math.hypot(1,d)
        z,h=normal_rule(n,[s*d*k/sd for s in (-1,1) for k in np.arange(.25,11.1,.25)])
        y=np.r_[d*z,sd*z]
        w=np.r_[p*h,(1-p)*h]
        v1=1/sd**2
        m0=-y/d
        m1=-d*y*v1
        if p:
            logodds=math.log(p*sd/((1-p)*d))-.5*(y/d)**2+.5*(y/sd)**2
            def means(u):
                tilted=m1-d*v1*u
                odds=logodds-d*u*(m0-m1)-.5*v1*(d*u)**2
                return expit(odds)*m0+expit(-odds)*tilted
            mean=means
            mbar=mean(0.)
            u=fixed(mean,np.minimum(0,mbar),np.maximum(0,mbar))
        else:
            mean=lambda u:m1-d*v1*u
            u=m1/(1+d*v1)
        m=np.r_[m0[:len(z)],m1[len(z):]]
        v=np.r_[0*z,0*z+v1]
        r=m-u
    err=np.max(abs(mean(u)-u)/(1+abs(u)))
    assert err < 2e-11, err
    def moments(logk):
        k=np.exp(logk)   # delta/sigma
        lam=d/k**2
        e=1+k*k*v
        informed=np.exp(-.5*(k*(r+lam*u))**2/e)/np.sqrt(e)
        uninformed=np.exp(-d*u*(r+.5*lam*u)+.5*v*(d*u)**2)
        t2=(1-lam)**2*(v+r*r)
        return (np.sum(w*informed),np.sum(w*uninformed),np.sum(w*t2))
    def objective(k):
        inf,un,_=moments(k)
        return inf-TARGET*un
    lo=.5*np.log(d)
    hi=max(1.,lo+1)
    while objective(hi)>0 and hi<140:
        hi+=2
    logk=brentq(objective,lo,hi,xtol=1e-13,rtol=1.e-14)
    inf,un,t2=moments(logk)
    sig=d*np.exp(-logk)
    lam=sig*sig/d
    assert 0<lam<1 and 0 < inf <= un <= 1+1e-12
    assert abs(inf/un-TARGET)<1e-11
    return dict(atom_mass=kind,delta=d,sigma=sig,lam=lam,trade_second=t2,
                loss_ratio=inf/un,foc_error=err,uninf_loss=un)

def run(n):
    # The binary rows use d=2/r where r is the separation in noise units.
    rows=[economy(d,p,n) for p in ['0','0.25','0.5','0.75']
          for d in (0.2,0.05,0.01,0.002,0.0004,0.00008,0.000016,0.0000032)]
    rows.extend(economy(2/r,'binary',n) for r in (3,4,5,6,7,8,10,12,14,16))
    rows.extend(economy(10.**(-j),'0.5',n) for j in range(7,13))
    return rows

def check():
    coarse,fine=run(16),run(32)
    err=max(max(abs(np.log(x['sigma']/y['sigma'])),abs(x['trade_second']-y['trade_second']))
            for x,y in zip(coarse,fine))
    print('Max difference in log sigma or trade second moment:',err)
    assert err < 1e-7, err
    for p in ['0','0.25','0.5','0.75','binary']:
        group=[r for r in fine if r['atom_mass']==p]
        r=group[-1]
        print(p,'delta, sigma, lambda, E[T^2]', *(f'{r[k]:.8g}' for k in ['delta','sigma','lam','trade_second']))
        if p=='binary':
            assert r['trade_second']<1e-9
            cent=2/r['delta']-np.sqrt(2*np.log(1/r['sigma']))
            print('binary centered spacing',cent,'limit',ndtri(TARGET))
            assert abs(cent-ndtri(TARGET))<0.15
        else:
            assert abs(r['trade_second']-(1-float(p)))<0.001
            if float(p)<TARGET:
                k=math.sqrt(((1-float(p))/(TARGET-float(p)))**2-1)
                assert abs(r['delta']/r['sigma']/k-1)<0.001
            if float(p)==TARGET:
                relative = r['lam']/r['sigma']**(4/3)
                print('critical lambda relative to prediction',relative)
                assert abs(relative-1)<0.015
            if float(p)==.75:
                x,w=normal_rule(48)
                z=(1-.75)/.75*x*np.exp(x*x/2)
                k=brentq(lambda t:.75*np.sum(w*np.exp(-.5*(t*z)**2))-TARGET,0,20)
                print('delta squared / sigma',r['delta']**2/r['sigma'],'limit',k)
                assert abs(r['delta']**2/r['sigma']/k-1)<0.001
    print('Max entry error',max(abs(r['loss_ratio']-TARGET) for r in fine))
    print('Max scaled FOC error',max(r['foc_error'] for r in fine))
    # Independent GS check. For a Gaussian signal Var(Theta|Y)=d^2/(1+d^2).
    for r in fine[:8]:
        assert abs(r['sigma']-r['delta']/math.sqrt(3*(1+r['delta']**2)))<1e-12
    high=math.sqrt(2/math.pi)/16  # half the L1 norm of the N(0,8^2) density derivative
    low=math.exp(-.5*(.15*math.pi)**2)/(3*math.pi)
    print('High-entry upper bound and low-entry lower bound:',high,low)
    assert low>high
    with (ROOT/'equilibria.csv').open('w',newline='',encoding='utf-8') as f:
        out=csv.DictWriter(f,fieldnames=list(fine[0]))
        out.writeheader()
        out.writerows(fine)
if __name__=='__main__':
    check()
