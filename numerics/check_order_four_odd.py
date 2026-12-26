"""Paper B, Section 4: tests of Theorems 4.3 and 4.4 for odd width (e = 1).

1. C_{4,n,2} for odd n by linear programming (minimize max 2^4 t^2 P(t) over P >= 0 on [0, 1],
   deg P <= n, P(0) = 1, on a grid), compared with 64/(n+2)^2 tan^2(pi/(2n+4)) (Theorem 4.4, l = 1).
2. The set U for (k, n) = (6, 3) and (8, 3), exactly: Q = t + q, A = t^a (t-1) Q^2,
   D_1 = ((a+1)t - a)Q + 2t(t-1)Q'; U consists of the q for which A takes one value at both roots of D_1
   and D_1 has distinct roots (Theorem 4.3: |U| = binom(a + m - 1, m) = a here).

Needs numpy, scipy, sympy.
"""
import numpy as np
import sympy as sp
from math import tan, pi, comb
from scipy.optimize import linprog


def lp_class2(k, n, grid=6000):
    t = np.linspace(0, 1, grid)
    V = np.vander(t, n + 1, increasing=True)[:, 1:]
    w = (2.0 ** k) * t ** (k / 2)
    A = np.vstack([np.hstack([w[:, None] * V, -np.ones((grid, 1))]), np.hstack([-V, np.zeros((grid, 1))])])
    b = np.concatenate([-w, np.ones(grid)])
    c = np.zeros(n + 1)
    c[-1] = 1
    r = linprog(c, A_ub=A, b_ub=b, bounds=[(None, None)] * (n + 1), method="highs")
    return r.x[-1]


print("1. C_{4,n,2}, odd n: LP and 64/(n+2)^2 tan^2(pi/(2n+4))")
for n in [1, 3, 5, 7]:
    print(n, lp_class2(4, n), 64 / (n + 2) ** 2 * tan(pi / (2 * n + 4)) ** 2)

print("2. U for k = 2a, n = 3 (m = 1)")
t, q, r1, r2 = sp.symbols("t q r1 r2")
from sympy.polys.polyfuncs import symmetrize

for a in [3, 4]:
    Q = t + q
    D1 = sp.expand(((a + 1) * t - a) * Q + 2 * t * (t - 1) * sp.diff(Q, t))
    A = t ** a * (t - 1) * Q ** 2
    dd = sp.expand(sp.cancel((A.subs(t, r1) - A.subs(t, r2)) / (r1 - r2)))
    expr, rest, defs = symmetrize(dd, [r1, r2], formal=True)
    assert rest == 0
    c2, c1, c0 = [D1.coeff(t, i) for i in (2, 1, 0)]
    E = sp.together(expr.subs({defs[0][0]: -c1 / c2, defs[1][0]: c0 / c2}))
    disc = sp.discriminant(D1, t)
    size = 0
    for f, _ in sp.factor_list(sp.numer(E))[1]:
        if sp.degree(f, q) == 0:
            continue
        spurious = sp.rem(disc, f, q) == 0
        if not spurious:
            size += sp.degree(f, q)
        print(" a =", a, "factor", f, "spurious (double root of D_1)" if spurious else "")
    print(" a =", a, "|U| =", size, " binom(a + m - 1, m) =", comb(a, 1))
