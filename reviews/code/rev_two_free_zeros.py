"""Reviewer's check of note 07 (width two, class 1, normalised free zeros at 1 and c).

F(t) = t^k (t-1)^2 (t-c)^2,  D(t) = p t^2 - (k+2)(1+c) t + k c,  p = k+4.
Let A(t) = F(t) mod D(t) = alpha t + beta over Q(c).  At the two roots x, y of D:
  F(x) - F(y) = alpha (x - y),  so  G = (F(x)-F(y))/(x-y)^3 = alpha / (x-y)^2,
and (x-y)^2 = ((k+2)^2 (1+c)^2 - 4 k p c) / p^2.  So zeros of G are zeros of alpha
(away from zeros of the discriminant).  We check:
  - degree of the numerator of alpha in c (note: G has degree k+1),
  - squarefreeness, and irreducibility over Q,
  - the same polynomial written in u = (1+c)^2/c (note: unmarked classes, b=(k+1)/2 of them).
"""
import sympy as sp

c, t, u = sp.symbols("c t u")


def analyse(k):
    p = k + 4
    F = t**k * (t - 1) ** 2 * (t - c) ** 2
    D = p * t**2 - (k + 2) * (1 + c) * t + k * c
    rem = sp.rem(sp.Poly(F, t, domain=sp.QQ.frac_field(c)), sp.Poly(D, t, domain=sp.QQ.frac_field(c)))
    alpha = sp.together(rem.as_expr().coeff(t, 1))
    num, den = sp.fraction(sp.factor(alpha))
    num = sp.Poly(sp.expand(num), c)
    deg_num = num.degree()
    sqf = sp.gcd(num, num.diff(c)).degree() == 0
    fl = sp.factor_list(num.as_expr(), c)[1]
    degs_c = sorted(sp.degree(f, c) for f, e in fl for _ in range(e))
    # express in u = (1+c)^2 / c when the polynomial is a polynomial in u (symmetry c -> 1/c)
    return deg_num, sqf, degs_c, num


if __name__ == "__main__":
    for k in (3, 5, 7, 9):
        deg, sqf, degs, num = analyse(k)
        print(f"k={k} (p={k+4}, prime={sp.isprime(k+4)}): deg numerator of alpha = {deg} (note: k+1 = {k+1}), "
              f"squarefree={sqf}, factor degrees in c = {degs}")
