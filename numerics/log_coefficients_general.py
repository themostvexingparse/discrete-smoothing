"""Computer algebra for open-questions/09-first-correction.md, Section 9, any order M (sympy).

    python numerics/log_coefficients_general.py 3        symbolic in the top coefficients w1, w2, ... (order 3: a minute)
    python numerics/log_coefficients_general.py 4 SEED   with random rational top coefficients (order 4: seconds);
                                                          the formula of order 4 was reconstructed from 5 seeds and checked on 3 more.

General order: log cal_E coefficients via the inverse function, to order M, symbolic in the top coefficients
w1=w_{k-2}, w2=w_{k-3}, ... of W (W(X) = X^{k-1} + w1 X^{k-2} + w2 X^{k-3} + ...), with k symbolic only through L_m = k*(...).
Unknowns at order m: odd polynomial R_m (degree 2m+1) and the top coefficients of W_m = w^{(m)}(0).
Identity: Z(Theta(z,eps),eps) = z, Z_j(theta(z)) = R_j(z), d/dtheta = (1/S) d/dz, S = theta'."""
import sympy as sp, sys
M=int(sys.argv[1]) if len(sys.argv)>1 else 4
z,u,eps=sp.symbols('z u eps')
NW=M+1                      # how many top coefficients of W to keep
import random
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 1)
WVALS=[sp.Rational(random.randint(1,9),random.randint(1,4)) for _ in range(NW)]
ws=WVALS if len(sys.argv)>2 else sp.symbols('w1:%d'%(NW+1))
LO=-(2*M+4)                 # truncation of Laurent series (lowest power kept)
def tr(e):
    e=sp.expand(e); return sp.Add(*[e.coeff(z,j)*z**j for j in range(LO,4*M+8)])
Wser=1+sum(ws[i]*u**(i+1) for i in range(NW))   # W(z^2)/z^(2k-2) in u = 1/z^2
S=tr(sp.series(Wser**sp.Rational(-1,2),u,0,NW+1).removeO().subs(u,z**-2))
Sinv=tr(sp.series(Wser**sp.Rational(1,2),u,0,NW+1).removeO().subs(u,z**-2))
D=lambda f: tr(Sinv*sp.diff(f,z))
# unknown W_j top coefficients: W_j(X) = sum_i c[j][i] X^(k-2-i); W_j(z^2)/W(z^2) as series in u
c={j:sp.symbols('c%d_0:%d'%(j,M-j+1)) for j in range(1,M+1)}
def WjW(j):
    num=sum(c[j][i]*u**(i+1) for i in range(len(c[j])))
    return tr(sp.series(num/Wser,u,0,NW+1).removeO().subs(u,z**-2))
# integrand derivatives: d^m/deps^m [ z^(k-1) W_eps^(-1/2) (1-eps z^2)^(-1/2) ] at eps=0, with W_eps = W + sum eps^j W_j/j!
e=sp.symbols('e')
Weps=1+sum(e**j/sp.factorial(j)*sp.Symbol('Y%d'%j) for j in range(1,M+1))   # W_eps/W with Y_j = W_j/W
integrand=Weps**sp.Rational(-1,2)*(1-e*z**2)**sp.Rational(-1,2)
ser=sp.series(integrand,e,0,M+1).removeO()
Rs={0:z}; thetas={}; sols={}
for m in range(1,M+1):
    # theta_m' from the integrand: m! [e^m] ser * S, with Y_j -> W_j/W series
    term=sp.expand(ser.coeff(e,m)*sp.factorial(m))
    subsY={sp.Symbol('Y%d'%j):WjW(j) for j in range(1,m+1)}
    thp=tr(tr(term.subs(subsY))*S)
    # unknown R_m
    rc=sp.symbols('r%d_0:%d'%(m,m+1))
    Rm=sum(rc[i]*z**(2*i+1) for i in range(m+1)); Rs[m]=Rm
    # theta_m from the identity: order eps^m of sum_j eps^j/j! sum_i D^i R_j * (Delta^i / i!) with Delta = sum_l eps^l theta_l/l!
    th_m=sp.Symbol('THM')
    Delta=sum(eps**l/sp.factorial(l)*(thetas[l] if l<m else th_m) for l in range(1,m+1))
    tot=0
    for j in range(0,m+1):
        Rj=Rs[j]; Di=Rj; 
        for i in range(0,m-j+1):
            if i>0: Di=D(Di)
            tot+=eps**j/sp.factorial(j)*Di*sp.expand(Delta**i)/sp.factorial(i)
    coeffm=sp.expand(tot).coeff(eps,m)
    rest=coeffm.subs(th_m,0)
    thm=tr(-sp.factorial(m)*tr(rest)*S)
    # match derivative
    eqd=sp.expand(sp.diff(thm,z)-thp)
    unknowns=list(rc)+list(c[m])
    eqs=[eqd.coeff(z,jj) for jj in range(-2*(M-m)-2,2*m+6)]
    eqs=[q for q in eqs if q!=0]
    sl=sp.solve(eqs,unknowns,dict=True)
    if not sl:
        print('no solution at order',m)
        for jj in range(-2*(M-m)-2,2*m+6): print(jj, sp.factor(eqd.coeff(z,jj)))
        break
    sl=sl[0]
    for kk in list(sl): pass
    Rs[m]=sp.expand(Rm.subs(sl)); thetas[m]=tr(thm.subs(sl))
    for j in range(1,m+1): c[j]=tuple(sp.sympify(x).subs(sl) for x in c[j])
    sols[m]=sl
    print('order',m,'r_m =',sp.factor(Rs[m].coeff(z,1)),flush=True)
# log Z expansion: L_m/k from r's via log(1 + sum eps^j r_j/j!)
r={m:Rs[m].coeff(z,1) for m in range(1,M+1)}
logser=sp.series(sp.log(1+sum(eps**j/sp.factorial(j)*r[j] for j in range(1,M+1))),eps,0,M+1).removeO()
for m in range(1,M+1):
    print('[eps^%d] log cal_E / k ='%m,sp.nsimplify(logser.coeff(eps,m)))
print('W top coefficients',ws)
