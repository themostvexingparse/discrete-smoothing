"""The first four coefficients of log(E_k(eps)/E_1(k)) from the recursion of Paper A, Section 5 (exact, with sympy).

What it checks: the recursion gives the coefficients stated in Theorem 5.1. What it does not prove: that the recursion
describes the constants; this is proved in the paper and in PaperA/ (Lean).

V = sum_s u_s X^(k-s) with u_0 = -eps and V(1/eps) = 0;  dV/deps = 2XV'P - 2kVP - 4XVP',  P = sum_r eps^r P_r, deg P_r <= r+1.
The coefficient of X^(k-t) is  -sum_j (2t+6j) u_(t+j) P_j = d u_t/deps,  and  d log E/deps = -k P(0).
"""
import sympy as sp
R=4; S=7
w=sp.symbols('w1:8')
U={(0,1):sp.Integer(-1),(1,0):sp.Integer(1)}
for s in range(2,S+1): U[(s,0)]=w[s-2]
P={}
u=lambda s,r: U.get((s,r),0) if (s,r) in U or s==0 else (0 if s==1 and r==0 else U[(s,r)])
x=sp.Symbol('x')
def coef(t,r):
    e=0
    for j in range(max(0,-t),r+2):
        for a in range(r+1):
            if j>r-a+1: continue
            uu=U.get((t+j,a),0) if t+j<=1 else U[(t+j,a)]
            if uu==0: continue
            e+=-(2*t+6*j)*uu*P[(j,r-a)]
    return e
for r in range(R):
    for j in range(r+1,-1,-1):
        t=1-j; P[(j,r)]=x
        if t==1:
            U[(1,r+1)]=sp.expand(-sum(U[(s,r+2-s)] for s in range(2,r+3)))
            rhs=(r+1)*U[(1,r+1)]
        elif t==0: rhs=-1 if r==0 else 0
        else: rhs=0
        P[(j,r)]=sp.expand(sp.solve(sp.expand(coef(t,r)-rhs),x)[0])
    for s in range(2,S-r): U[(s,r+1)]=sp.expand(coef(s,r)/(r+1))
w1,w2,w3,w4=w[:4]
paper=[w1/6,(7*w1**2+2*w2)/180,(62*w1**3+67*w1*w2+6*w3)/5670,(1143*w1**4+2404*w1**2*w2+446*w2**2+696*w1*w3+36*w4)/340200]
for r in range(R):
    c=-P[(0,r)]/(r+1); print('coefficient',r+1,'of log E / k:',sp.factor(c),' equals paper:',sp.expand(c-paper[r])==0)
for q in sorted(P): print('coefficient of eps^%d X^%d in P:' % (q[1], q[0]), P[q])
