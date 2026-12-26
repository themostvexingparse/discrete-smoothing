"""Independent check (reviewer's own code, not from numerics/).

Class 1, width n, difference order k, from the division system of the paper:
  Q monic of degree n, F = t^k Q^2, D = k Q + 2 t Q',  L = F(1) = Q(1)^2,
  require D | (F - L) (equivalent to D^2 | F - L for simple roots of D).
The remainder of F - L modulo D has degree < n; its n coefficients are the
equations.  We take a random rational linear form X of the coefficients,
compute the lex Groebner basis with X, and factor the univariate eliminant
over Q.  Factor degrees are Galois orbit sizes of the linear form's values
(a generic form separates the solutions).

Usage: python rev_class1_eliminant.py k n [seed]
"""
import sys
import random
import sympy as sp

k = int(sys.argv[1])
n = int(sys.argv[2])
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
random.seed(seed)

t = sp.symbols("t")
X = sp.symbols("X")
cs = sp.symbols(f"c1:{n+1}") if n > 0 else ()

Q = t**n + sum(cs[i] * t**(n - 1 - i) for i in range(n))
D = sp.expand(k * Q + 2 * t * sp.diff(Q, t))
F = sp.expand(t**k * Q**2)
L = sp.expand(Q.subs(t, 1) ** 2)

rem = sp.rem(sp.Poly(sp.expand(F - L), t, domain=sp.QQ[cs]) if n > 0 else sp.Poly(F - L, t),
             sp.Poly(D, t, domain=sp.QQ[cs]) if n > 0 else sp.Poly(D, t))
rem_coeffs = [sp.expand(c) for c in rem.all_coeffs()] if n > 0 else []
eqs = [c for c in rem_coeffs if c != 0]
print("number of equations:", len(eqs))

if n == 0:
    print("n = 0: single solution Q = 1, B = 1")
    sys.exit(0)

nu = sum(random.randint(1, 9) * c for c in cs)
# Saturate by the non-degeneracy the proof gives for solutions:
# D(1) != 0, Q(1) != 0, Q(0) != 0, disc(D) != 0 (simple roots of D).
S = sp.symbols("S")
disc = sp.expand(sp.discriminant(sp.Poly(D, t)))
P = sp.expand(D.subs(t, 1) * Q.subs(t, 1) * Q.subs(t, 0) * disc)
gens = [S] + list(cs) + [X]
G = sp.groebner(eqs + [X - nu, S * P - 1], *gens, order="lex")
uni = [g for g in G.exprs if g.free_symbols <= {X}]
if not uni:
    print("no univariate eliminant found")
    sys.exit(1)
ev = sp.Poly(uni[-1], X)
print("eliminant degree:", ev.degree(), " squarefree:", sp.gcd(ev, ev.diff(X)).degree() == 0)
fl = sp.factor_list(ev.as_expr(), X)
print("factor degrees:", sorted(sp.Poly(f, X).degree() for f, e in fl[1] for _ in range(e)))
