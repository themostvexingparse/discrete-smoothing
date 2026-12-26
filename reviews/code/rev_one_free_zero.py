"""Reviewer's check of note 05 table (one free zero, h = 2 class 1 n=1; h = 4 class 2 n=2).

Equation from the note (re-derived here): with N = k + h,
   F = t^k (t-c)^h,  critical point x = k c / N,  F(1) = F(x)  <=>  (N x - k)^h = h^h x^N,  x != 1.
We take g(x) = (N x - k)^h - h^h x^N, remove the double root (x-1)^2, factor over Q,
and compare factor degrees with the note's table:
  k odd: k+h-2 (irreducible);  h=2,k=2a: a-1, a+1;  h=4,k=2a, a odd: a, a+2;
  h=4,k=4a: a-1, a+1, 2(a+1).
Also prints the odd-order polynomial f(z) irreducibility for odd k (note 05, Odd orders).
"""
import sympy as sp

x, z = sp.symbols("x z")


def table_degrees(h, k):
    N = k + h
    g = sp.expand((N * x - k) ** h - h ** h * x ** N)
    q, r = sp.div(sp.Poly(g, x), sp.Poly((x - 1) ** 2, x))
    assert r.is_zero, "(x-1)^2 should divide g"
    fl = sp.factor_list(q.as_expr(), x)[1]
    degs = sorted(sp.degree(f, x) for f, e in fl for _ in range(e))
    return degs


def predicted(h, k):
    if k % 2 == 1:
        return [k + h - 2]
    if h == 2:
        a = k // 2
        return sorted([a - 1, a + 1]) if a - 1 > 0 else [a + 1]
    if h == 4 and k % 4 == 2:
        a = k // 2
        return sorted([a, a + 2]) if a % 2 == 1 else None
    if h == 4 and k % 4 == 0:
        a = k // 4
        return sorted([a - 1, a + 1, 2 * (a + 1)]) if a >= 2 else sorted([a + 1, 2 * (a + 1)])
    return None


def odd_order_irreducible(h, k):
    N = k + h
    f = sp.cancel((h * z ** N - N * z ** h + k) / (z - 1) ** 2)
    fl = sp.factor_list(sp.expand(f), z)[1]
    return len(fl), [sp.degree(p, z) for p, e in fl]


if __name__ == "__main__":
    for h in (2, 4):
        for k in range(1, 13):
            got = table_degrees(h, k)
            pred = predicted(h, k)
            tag = "" if pred is None else ("MATCH" if got == pred else "DIFF")
            print(f"h={h} k={k:2d} factor degrees={got} note={pred} {tag}")
    print("odd-order f(z) factorisation (number of factors, degrees):")
    for h in (2, 4):
        for k in (1, 3, 5, 7, 9, 11, 13):
            print(f"  h={h} k={k}: {odd_order_irreducible(h, k)}")
