"""Compare class 1 marked tree counts with small rational eliminants.

Run with python numerics/check_marked_trees.py. Requires SymPy and python-flint.
The test uses the division system, without recovering any tree from its roots.
"""
from collections import Counter
from itertools import product
from math import comb, gcd

from flint import fmpq, fmpq_mat
from sympy import Poly, QQ, div, expand, groebner, prod, symbols


def lengths(k, n):
    if k == 1:
        yield (2*n+1,)
        return
    for a in range(n+1):
        for tail in lengths(k-1, n-a):
            yield (2*a+1,) + tail


def invariants(arms):
    k = len(arms)
    r = sum(arms == arms[i:]+arms[:i] for i in range(k))
    if k % 2:
        return r, gcd(*arms)
    offsets = [t-(-1)**i*arms[0] for i, t in enumerate(arms)]
    g = gcd(*offsets)
    return r, g, gcd(arms[0], g), sum(t % (2*g) == 0 for t in offsets)


def exact_degrees(k, n):
    if n == 0:
        return [1]
    c = symbols('c1:'+str(n+1))
    t = symbols('t')
    q = t**n + sum(z*t**(n-1-i) for i, z in enumerate(c))
    f = Poly(t**k*q**2, t)
    d = Poly(k*q+2*t*q.diff(t), t)
    h, remainder = div(f, d*d)
    s, rem = div(remainder.diff(t), d)
    assert rem.is_zero
    equations = [a for a in s.all_coeffs() if a != 0]+[h.eval(1)]
    gb = groebner(equations, *c, order='grevlex', domain=QQ)
    leading = [g.LM(order=gb.order).exponents for g in gb.polys]
    bounds = [min(r[i] for r in leading if sum(r) == r[i]) for i in range(n)]
    basis = [a for a in product(*map(range, bounds))
             if not any(all(x >= y for x, y in zip(a, b)) for b in leading)]
    index = {a: i for i, a in enumerate(basis)}
    size = comb(n+k-1, n)
    assert len(basis) == size
    form = sum((3**i+i)*z for i, z in enumerate(c))
    mat = fmpq_mat(size, size)
    for j, a in enumerate(basis):
        term = form*prod(z**i for z, i in zip(c, a))
        value = gb.reduce(expand(term))[1]
        for monomial, coeff in Poly(value, *c).terms():
            mat[index[monomial], j] = fmpq(int(coeff.p), int(coeff.q))
    factors = mat.charpoly().numer().factor()[1]
    assert all(e == 1 for _, e in factors), 'linear form did not separate'
    return sorted(f.degree() for f, _ in factors)


def check(k, n):
    counts = Counter(invariants(a) for a in lengths(k, n))
    degrees = exact_degrees(k, n)
    print((k, n), degrees, flush=True)
    assert sorted(counts.values()) == degrees


if __name__ == '__main__':
    for case in [(1, 0), (1, 2), (2, 2), (2, 5), (3, 2), (3, 3), (3, 4),
                 (4, 1), (4, 2), (4, 3), (4, 4), (5, 2), (6, 1), (6, 2),
                 (8, 2), (9, 2), (12, 2)]:
        check(*case)
