"""Exact class 2 width-three computations, with python-flint.

Use the original division by D squared. For the small prime order
exceptions we also test Frobenius.
"""
from flint import fmpq_poly, fmpz_poly, nmod_poly

X = fmpz_poly([0, 1])


def division(k):
    n = k+6
    c = fmpq_poly([0, 1])
    s, u = ((k+2)*c+(k+4))/n, k*c/n
    # Multiply successively by t-b and reduce modulo (t^2-s*t+u)^2.
    y, z, v, w = [fmpq_poly([i]) for i in (1, 0, 0, 0)]
    for b, count in [(0, k), (1, 2), (c, 4)]:
        for _ in range(count):
            y, z, v, w = (-b*y-u*u*w, y-b*z+2*s*u*w,
                          z-b*v-(s*s+2*u)*w, v+(2*s-b)*w)
    assert 2*v == -3*s*w and z == 3*u*w
    assert w.degree() == k+3
    return w.numer(), y


def degrees(f):
    factors = f.factor()[1]
    assert all(e == 1 for _, e in factors)
    return sorted(p.degree() for p, _ in factors)


def reduction(f, p):
    g = nmod_poly([int(c) % p for c in f.coeffs()], p)
    assert g.degree() == f.degree()
    return degrees(g)


def check():
    samples = {
        5: (41, [1, 3, 4]),
        7: (17, [1, 1, 3, 5]),
        11: (23, [1, 2, 11]),
        13: (37, [1, 2, 13]),
        17: (5, [3, 17]),
        19: (37, [1, 3, 4, 14]),
        23: (67, [2, 3, 21]),
        31: (41, [2, 5, 27]),
        37: (47, [1, 3, 10, 26]),
        43: (17, [1, 2, 3, 5, 7, 28]),
        61: (11, [3, 5, 22, 34]),
        67: (137, [2, 3, 4, 61]),
        73: (41, [1, 2, 11, 21, 41]),
    }
    for k in range(1, 102, 2):
        f, level = division(k)
        if k in samples:
            p, expected = samples[k]
            actual = reduction(f, p)
            assert actual == expected
            assert any([d for d in actual if d % j == 0] == [j] for j in (2, 3))
        ds = degrees(f)
        print(k, ds)
        if k == 1:
            assert ds == [2, 2]
            for q in [4*X**2-3*X+1, 16*X**2-68*X+25]:
                assert not f % q
                q = fmpq_poly(q)
                gcd, inv, _ = (fmpq_poly(X)**4).xgcd(q)
                assert gcd == 1
                print('Y modulo', q, '=', (4*level*inv) % q)
        else:
            # Note 06 claims irreducibility for every odd k > 1, k = 1 mod 3 included.
            assert ds == [k+3], (k, ds)
        if k in (7, 13, 19):
            p = {7: 19, 13: 41, 19: 151}[k]
            assert reduction(f, p) == [k+3]
        if k == 3:
            assert reduction(f, 13) == [1, 2, 3]


if __name__ == '__main__':
    check()
