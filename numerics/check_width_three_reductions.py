"""Recompute the table of reductions in Paper B, Theorem 7.1(2), with sympy.

Separate from check_width_three.py: here G(c) = H_{x,y}(F) is computed from the
operator H of Paper B, Section 6.1, for F = t^k (t-1)^2 (t-c)^4, through the
recurrences for (x^i - y^i)/(x - y) and x^i + y^i in s = x + y and P = xy, which
are affine in c.  For each prime order p of the table the script checks the end
coefficients (7.1), that the reduction of G modulo the listed prime has full
degree and is square-free, its factor degrees, and that a power of Frobenius is a
single transposition or a single 3-cycle.

Run with Python 3.12.2 and sympy 1.14.0; it takes about a minute.
"""
from sympy import symbols, Poly, QQ, ZZ

c, t = symbols('c t')


def G_poly(k):
    N = k + 6
    s = Poly(((k + 2) * c + k + 4) / QQ(N), c, domain=QQ)
    P = Poly(k * c / QQ(N), c, domain=QQ)
    F = Poly(t**k * (t - 1)**2 * (t - c)**4, t, c)
    e = [Poly(0, c, domain=QQ), Poly(1, c, domain=QQ)]
    pw = [Poly(2, c, domain=QQ), s]
    for _ in range(2, N + 1):
        e.append(s * e[-1] - P * e[-2])
        pw.append(s * pw[-1] - P * pw[-2])
    # numerator of H(t^i) divided by (x - y) is e_i - (i/2) p_{i-1}; then divide by (x - y)^2 = s^2 - 4P
    num = Poly(0, c, domain=QQ)
    for (i, j), coef in zip(F.monoms(), F.coeffs()):
        if i >= 3:
            num += Poly(coef * c**j, c, domain=QQ) * (e[i] - QQ(i, 2) * pw[i - 1])
    q, r = num.div(s * s - 4 * P)
    assert r.is_zero
    return q


TABLE = {5: (41, [1, 3, 4]), 7: (17, [1, 1, 3, 5]), 11: (23, [1, 2, 11]), 13: (37, [1, 2, 13]),
         17: (5, [3, 17]), 19: (37, [1, 3, 4, 14]), 23: (67, [2, 3, 21]), 31: (41, [2, 5, 27]),
         37: (47, [1, 3, 10, 26]), 43: (17, [1, 2, 3, 5, 7, 28]), 61: (11, [3, 5, 22, 34]),
         67: (137, [2, 3, 4, 61]), 73: (41, [1, 2, 11, 21, 41])}

for p, (q, claimed) in TABLE.items():
    N, B = p + 6, p + 3
    G = G_poly(p)
    assert G.degree() == B
    assert G.eval(0) * QQ(N)**B == 4 * (p + 4)**(p + 1)
    assert G.LC() * QQ(N)**B == 4**4 * (p + 2)**(p - 1)
    Gz = G.clear_denoms()[1].set_domain(ZZ)
    Gq = Poly(Gz.as_expr(), c, modulus=q)
    assert Gq.degree() == B
    assert Gq.gcd(Gq.diff(c)).degree() == 0
    degs = sorted(Poly(g, c, modulus=q).degree() for g, m in Gq.factor_list()[1] for _ in range(m))
    assert degs == sorted(claimed), (p, degs)
    assert any(degs.count(d) == 1 and all(x % d for x in degs if x != d) for d in (2, 3))
    print(p, q, degs, "ok")
print("all rows of the table confirmed")
