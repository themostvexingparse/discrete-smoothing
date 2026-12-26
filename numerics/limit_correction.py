"""Test for open-questions/09-first-correction.md. W_nu from the finite problem (class 1, integer k) against the limit W: is nu^2 (W_nu - W) -> W1, and what is W1?
Vt(t) = N^2 (L - F(t)) / (D(t)^2 (1 - t)), W_nu(tau) = (2nu)^(2(k-1)) Vt(tau/(2nu)^2); interpolation at tau = 1..k."""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
import numpy as np
import limit_constants as Lc
from mpmath import mp, mpf, matrix, lu_solve
def finite(k,n):
    a=k
    y=((1-np.cos((np.arange(n)+.5+a/4)*np.pi/(n+a/2)))/2)
    for _ in range(80):
        z=np.concatenate([[0.0],y]); lo,hi=z[:-1].copy(),z[1:].copy()
        for _ in range(75):
            m=(lo+hi)/2; s=a/m+(2/(m[:,None]-y[None,:])).sum(1)
            lo,hi=np.where(s>0,m,lo),np.where(s>0,hi,m)
        p=np.concatenate([(lo+hi)/2,[1.0]])
        g=a*np.log(p)+2*np.log(np.abs(p[:,None]-y[None,:])).sum(1)
        A=2/(p[:,None]-y[None,:]); st=np.linalg.solve(A[1:]-A[:-1],g[1:]-g[:-1])
        sc=1.0
        while True:
            new=y+sc*st
            if new[0]>0 and new[-1]<1 and np.all(np.diff(new)>0): break
            sc/=2
        y=new
        if np.max(np.abs(st/y))<1e-15: break
    return y, g.mean()
def Wnu(k,n):
    y,logL=finite(k,n); N=2*n+k; nu=n+k/2
    taus=np.arange(1,k+1,dtype=float); vals=[]
    for tau in taus:
        t=tau/(2*nu)**2
        logF=k*np.log(t)+2*np.log(np.abs(t-y)).sum()
        D=np.prod(t-y)*(k+2*t*np.sum(1/(t-y)))
        Vt=N**2*(np.exp(logL)-np.exp(logF))/(D**2*(1-t))
        vals.append((2*nu)**(2*(k-1))*Vt)
    # monic degree k-1 polynomial through k points: solve for lower coefficients
    M=np.array([[tau**i for i in range(k-1)] for tau in taus[:k-1]]); rhs=np.array(vals[:k-1])-taus[:k-1]**(k-1)
    w=np.linalg.solve(M,rhs)
    check=sum(w[i]*taus[-1]**i for i in range(k-1))+taus[-1]**(k-1)-vals[-1]
    return w, check/vals[-1], nu
for k in (2,3,4,5):
    wl=[float(x) for x in Lc.solve(k,20)[0]]
    print('k',k,'limit w',[round(x,6) for x in wl])
    for n in (20,40,80):
        w,chk,nu=Wnu(k,n)
        print('   n',n,'monic check',f'{chk:.1e}','nu^2(w_nu - w)/w:',[round(nu**2*(a-b)/b,5) for a,b in zip(w,wl)], ' k w_{k-2}/12 =',round(k*wl[-1]/12,5))
