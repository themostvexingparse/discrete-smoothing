"""Exact tests from the original Euclidean quotient, using python-flint.
Run with no arguments. Does not use the change of variables in the proof.
"""
from math import comb
from flint import fmpq, fmpq_poly, fmpz_poly, nmod_poly

X = fmpz_poly([0, 1])


def prime(p):
    return p > 1 and all(p % i for i in range(2, int(p**0.5)+1))


def quotient(k, h):
    # Divide each t^i term of t^k(t-c)^h by ((k+h)t-kc)^2.
    # The t^i quotient at 1, apart from (k+h)^-2,
    # is the sum over j=0,...,i-2 of (j+1)(kc/(k+h))^j.
    out = fmpq_poly([])
    for l in range(h+1):
        tdeg = k+l
        q = fmpq_poly([(j+1)*fmpq(k, k+h)**j for j in range(tdeg-1)])
        out += q * fmpq_poly([0, 1])**(h-l)*((-1)**(h-l)*comb(h, l))
    return out.numer()


def value_polynomial(f, h):
    # Push the roots c to w=1-1/c and then to w^h = Y/4^k.
    g = fmpz_poly(list(reversed(f.coeffs())))(1-X)
    while h > 1:
        g = fmpz_poly((g*g(-X)).coeffs()[::2])
        h //= 2
    return g


def degrees(f):
    factors = f.factor()[1]
    assert all(e == 1 for _, e in factors)
    return sorted(p.degree() for p, _ in factors)


def transposition(f):
    # A single quadratic and only odd degrees otherwise.
    for p in range(3, 3000, 2):
        if not prime(p) or int(f[f.degree()]) % p == 0:
            continue
        g = nmod_poly([int(c) % p for c in f.coeffs()], p)
        factors = g.factor()[1]
        if any(e != 1 for _, e in factors):
            continue
        ds = sorted(q.degree() for q, _ in factors)
        if [d for d in ds if d % 2 == 0] == [2]:
            return p, ds
    return None


if __name__ == '__main__':
    for h in (2, 4):
        for k in range(1, 61):
            f = quotient(k, h)
            g = value_polynomial(f, h)
            ds = degrees(f)
            assert ds == degrees(g) and sum(ds) == k+h-2
            if k % 2:
                assert ds == [k+h-2]
            elif h == 4 and k % 4 == 2:
                assert ds == [k//2, k//2+2]
            else:
                a = k//h
                trial = sorted(v for v in (a-1, a+1, 2*(a+1) if h == 4 else 0) if v)
                if ds != trial:
                    print('extra split', k, h, ds, flush=True)
                if prime(a+1) or prime(a) or (a+1)&a == 0 or a&(a-1) == 0:
                    assert ds == trial
            if h == 2 and k % 2 and prime(k):
                witness = transposition(f)
                assert witness is not None
                print('degree', k, 'prime and cycle degrees', witness, flush=True)
            if h == 4 and k in (3, 5, 7):
                expected = {3: (17, [2, 3]), 5: (17, [2, 5]), 7: (29, [1, 2, 3, 3])}
                assert transposition(f) == expected[k]
        print('tested', h, 'through 60', flush=True)
