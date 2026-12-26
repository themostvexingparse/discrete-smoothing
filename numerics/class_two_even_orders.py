"""Test for open-questions/10-even-orders-class-two.md (about 30 seconds).
Part 1: ((n+a)/2)^(2a) C_{2a,n,2} for 20 <= n <= 60 against 1/(n+a)^2: a fit to the even widths predicts the odd widths.
Part 2: the identity of the Lemma at odd widths."""
import numpy as np
def solve(a,m,e):
    # equal peaks of t^(a/2)(1-t)^(e/2)|Q(t)|, Q degree m, all m+1 (e=0) or m+1 interior (e=1) peaks
    y=((1-np.cos((np.arange(m)+.5+a/4)*np.pi/(m+a/2+e/2)))/2)
    for _ in range(100):
        z=np.concatenate([[0.0],y]+([[1.0]] if e else [])); lo,hi=z[:-1].copy(),z[1:].copy()
        for _ in range(80):
            mid=(lo+hi)/2; s=a/mid-(e/(1-mid) if e else 0)+(2/(mid[:,None]-y[None,:])).sum(1)
            lo,hi=np.where(s>0,mid,lo),np.where(s>0,hi,mid)
        p=(lo+hi)/2
        if not e: p=np.concatenate([p,[1.0]])
        g=a*np.log(p)+(e*np.log(1-p) if e else 0)+2*np.log(np.abs(p[:,None]-y[None,:])).sum(1)
        A=2/(p[:,None]-y[None,:]); st=np.linalg.solve(A[1:]-A[:-1],g[1:]-g[:-1])
        sc=1.0
        while True:
            new=y+sc*st
            if new[0]>0 and new[-1]<1 and np.all(np.diff(new)>0): break
            sc/=2
        y=new
        if np.max(np.abs(st/y))<1e-15: break
    # C_{2a,n,2} = 2^(2a) max t^a (1-t)^e Q^2/Q(0)^2 = 2^(2a) exp(g)/prod(y)^2
    return 2**(2*a)*np.exp(g.mean()-2*np.log(y).sum())
for a in (2,3,4,5):
    ns=list(range(20,61)); eps=[]; s=[]
    for n in ns:
        m,e=divmod(n,2); C=solve(a,m,e); eps.append(1/(n+a)**2); s.append(((n+a)/2)**(2*a)*C)
    eps=np.array(eps); s=np.array(s); ev=np.array([n%2==0 for n in ns])
    c=np.polyfit(eps[ev],s[ev],4); pred=np.polyval(c,eps[~ev])
    exact = (lambda n: ((n+2)/2)**4*64/(n+2)**2*np.tan(np.pi/(2*n+4))**2) if a==2 else None
    print('a',a,'max |odd - even-fit|/s =',np.max(np.abs(pred-s[~ev])/s[~ev]),
          ' max |even residual| =',np.max(np.abs(np.polyval(c,eps[ev])-s[ev])/s[ev]),
          (' k=4 exact check '+str(max(abs(exact(n)-v)/v for n,v in zip(ns,s)))) if exact else '')

def roots(a,m):
    # same solver for odd widths, returning the zeros of Q
    y=((1-np.cos((np.arange(m)+.5+a/4)*np.pi/(m+a/2+1/2)))/2)
    for _ in range(100):
        z=np.concatenate([[0.0],y,[1.0]]); lo,hi=z[:-1].copy(),z[1:].copy()
        for _ in range(80):
            mid=(lo+hi)/2; s=a/mid-1/(1-mid)+(2/(mid[:,None]-y[None,:])).sum(1)
            lo,hi=np.where(s>0,mid,lo),np.where(s>0,hi,mid)
        p=(lo+hi)/2
        g=a*np.log(p)+np.log(1-p)+2*np.log(np.abs(p[:,None]-y[None,:])).sum(1)
        A=2/(p[:,None]-y[None,:]); st=np.linalg.solve(A[1:]-A[:-1],g[1:]-g[:-1])
        sc=1.0
        while True:
            new=y+sc*st
            if new[0]>0 and new[-1]<1 and np.all(np.diff(new)>0): break
            sc/=2
        y=new
        if np.max(np.abs(st/y))<1e-15: break
    return y
for a,n in ((2,5),(3,7),(4,9),(5,11)):
    m=n//2; y=roots(a,m); nu=(n+a)/2; eps=1/(4*nu*nu)
    Psi=lambda z: z**a*np.sqrt(1-eps*z*z)*np.prod(1-eps*z*z/y)
    E2=nu**(2*a)*solve(a,m,1)
    h=1e-6; d=lambda z:(Psi(z+h)-Psi(z-h))/(2*h)
    zs=np.array([0.4,0.9,1.3,1.8,2.4,3.1,3.7])
    vals=np.array([z**(2*a-2)*(E2-Psi(z)**2)/(d(z)**2*(1-eps*z*z)) for z in zs]); X=zs**2
    if a>1:
        w=np.linalg.solve(np.vander(X[:a-1],a-1,increasing=True),vals[:a-1]-X[:a-1]**(a-1))
    else: w=np.array([])
    pred=np.array([sum(w[i]*x**i for i in range(a-1))+x**(a-1) for x in X])
    print(a,n,'max rel deviation',np.max(np.abs(pred-vals)/vals),' E^2 vs a^2 W(0):',E2,a*a*w[0])
