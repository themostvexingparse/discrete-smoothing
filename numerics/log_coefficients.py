"""Computer algebra for open-questions/09-first-correction.md, Section 9 (sympy, about 20 seconds).

Coefficients of log cal_E via the inverse function Z(theta, eps): R_m = Z_m(theta(z)) are odd polynomials.
R1 = -t1/T', R2 = -(t2 - (t1^2/T')')/T', R3 = -(t3 - 3(t1 t2/T')' + ((t1^3/T')'/T')')/T'  (T' = theta').
At infinity: theta' = S(z) = z^(k-1) W(z^2)^(-1/2) = 1 + s1/z^2 + s2/z^4 + s3/z^6 + ..., in terms of a = w_{k-2}, b = w_{k-3}, c = w_{k-4}.
theta_m' = d^m/deps^m [ z^(k-1) W_eps^(-1/2) (1 - eps z^2)^(-1/2) ]; W_m(z^2)/W(z^2) = leading terms only.
L_m = (log cal_E)^(m)(0): L1 = k r1, L2 = k(r2 - r1^2), L3 = k(r3 - 3 r1 r2 + 2 r1^3), r_m = [z^1] R_m."""
import sympy as sp
z,a,b,c,k=sp.symbols('z a b c k')
u=sp.symbols('u')  # u = 1/z^2
ORD=6
# S = (1 + a u + b u^2 + c u^3)^(-1/2) as series in u
Su=sp.series((1+a*u+b*u**2+c*u**3)**sp.Rational(-1,2),u,0,4).removeO()
S=sp.expand(Su.subs(u,1/z**2))
# W1 coefficients (X^{k-2}, X^{k-3}): omega1, omega2 ; W1/W = omega1 u + (omega2 - a omega1) u^2 + ...
om1=sp.Rational(2,3)*(a**2-b); om2=a*b-c
W1W=sp.expand((om1*u+(om2-a*om1)*u**2).subs(u,1/z**2))
def trunc(e,lo=-3):
    e=sp.expand(e); return sum(e.coeff(z,j)*z**j for j in range(lo,12))
# first order: theta1 = U S with U = (z^3 - a z)/6 (from R1 = (a z - z^3)/6)
U=(z**3-a*z)/6
th1=sp.expand(U*S)
# theta1' check against formula: S*(z^2/2 - (1/2)W1/W)
chk=sp.expand(sp.diff(th1,z)-trunc(S*(z**2/2-W1W/2),-4))
print('check theta1:',[sp.simplify(chk.coeff(z,j)) for j in range(-2,6)])
# second order: R2 = A z^5 + B z^3 + C z unknown; theta2 = -S R2 + (U^2 S)'; impose theta2' matches formula with unknown nu1 (W2/W = nu1 u + ...)
A,B,C,nu1,nu2=sp.symbols('A B C nu1 nu2')
R2=A*z**5+B*z**3+C*z
th2=sp.expand(-S*R2+sp.diff(U**2*S,z))
W2W=sp.expand((nu1*u+nu2*u**2).subs(u,1/z**2))
form2=sp.expand(S*(sp.Rational(3,4)*W1W**2-sp.Rational(1,2)*W2W-z**2/2*W1W+sp.Rational(3,4)*z**4))
diff2=sp.expand(sp.diff(th2,z)-form2)
eqs=[diff2.coeff(z,j) for j in range(-2,5)]
sol=sp.solve([e for e in eqs if e!=0],[A,B,C,nu1],dict=True)
print('second order:',sol)
s2=sol[0]; R2s=R2.subs(s2); th2s=sp.expand(th2.subs(s2))
# third order: R3 = P z^7 + Q z^5 + Rr z^3 + D z ; theta3 = -S R3 + 3 (t1 t2/S)' - ((t1^3/S)'/S)'
P_,Q_,Rr,D=sp.symbols('P Q Rr D')
R3=P_*z**7+Q_*z**5+Rr*z**3+D*z
Sinv=sp.expand(sp.series((1+a*u+b*u**2+c*u**3)**sp.Rational(1,2),u,0,4).removeO().subs(u,1/z**2))  # 1/S
t1S=sp.expand(th1*Sinv)   # = U
th3=sp.expand(-S*R3+3*sp.diff(trunc(th1*th2s*Sinv,-6),z)-sp.diff(trunc(sp.diff(trunc(th1**3*Sinv,-6),z)*Sinv,-6),z))
nu3=sp.symbols('nu3')
W3W=nu3/z**2
form3=sp.expand(S*(-sp.Rational(15,8)*W1W**3+sp.Rational(9,4)*W1W*W2W.subs(s2)-sp.Rational(1,2)*W3W
       +3*(z**2/2)*(sp.Rational(3,4)*W1W**2-sp.Rational(1,2)*W2W.subs(s2))
       +3*(sp.Rational(3,4)*z**4)*(-sp.Rational(1,2)*W1W)+sp.Rational(15,8)*z**6))
diff3=sp.expand(sp.diff(th3,z)-form3)
eqs3=[diff3.coeff(z,j) for j in range(-0,8)]
sol3=sp.solve([e for e in eqs3 if e!=0],[P_,Q_,Rr,D],dict=True)
print('third order:',sol3)
r1=a/6; r2=s2[C]; r3=sol3[0][D]
L1=k*r1; L2=sp.factor(k*(r2-r1**2)); L3=sp.factor(k*(r3-3*r1*r2+2*r1**3))
print('L1',L1,' L2',L2,' L3',L3)
c3=sp.factor(sp.expand((L3+3*L1*L2+L1**3)/6))
print('c3 =',c3)
print('k=2 check (b=c=0, a=w): c3 =',sp.factor(c3.subs({k:2,b:0,c:0})),' expected 17 a^3/315')
