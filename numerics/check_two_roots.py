"""Class 1 at width two. Eliminate Y from the original division system.
Requires SymPy and python-flint. Run with no arguments.
"""
from math import comb
from flint import fmpq, fmpq_mat
from sympy import QQ, Poly, div, expand, groebner, symbols


def run(k):
    c, d, t = symbols('c d t')
    q = t**2+c*t+d
    den = Poly(k*q+2*t*q.diff(t), t)
    h, r = div(Poly(t**k*q**2, t), den**2)
    s, rem = div(r.diff(t), den)
    assert rem.is_zero and s.degree() == 0
    gb = groebner([s.nth(0), h.eval(1)], c, d, order='grevlex', domain=QQ)
    lead = [poly.LM(order=gb.order).exponents for poly in gb.polys]
    imax = min(i for i, j in lead if j == 0)
    jmax = min(j for i, j in lead if i == 0)
    basis = [(i, j) for i in range(imax) for j in range(jmax)
             if not any(i >= x and j >= y for x, y in lead)]
    size = len(basis)
    assert size == comb(k+1, 2)
    index = dict(zip(basis, range(size)))

    def multiply(u):
        a = fmpq_mat(size, size)
        for col, (i, j) in enumerate(basis):
            f = gb.reduce(expand(c**i*d**j*u))[1]
            for mon, z in Poly(f, c, d).terms():
                a[index[mon], col] = fmpq(int(z.p), int(z.q))
        return a

    # Y/4^k is the square of the ratio Q(1)/Q(0).
    ratio = multiply(d).solve(multiply(1+c+d))
    poly = (ratio*ratio).charpoly().numer()
    factors = [(q.degree(), e) for q, e in poly.factor()[1]]
    print(k, factors, flush=True)
    assert factors == [(size, 1)]


if __name__ == '__main__':
    for order in (3, 5, 7, 9):
        run(order)
