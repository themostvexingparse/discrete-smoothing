"""Tests of the arithmetic criterion in class 1 at width two.
Use python-flint to rule out rational factor degrees by finite field reductions.
"""
from flint import fmpz_poly, nmod_poly
from math import prod
from sympy import factorint, primerange

X = fmpz_poly([0, 1])


def sufficient(k):
    def rad(a):
        return prod(factorint(a))
    simple = [p for p, e in factorint(k).items() if e == 1]
    return (k >= 1024 and max(simple, default=0) >= 17 and
            rad(k+4)**2*rad(k+2)**2*prod(simple) > k*k*(k+1)**2*(k//prod(simple))**2)


def descent(k):
    # Write the reciprocal quotient as x^b H(x+1/x).
    q, r = divmod(k*(X**(k+4)-1)-(k+4)*(X**(k+2)-X**2), (X-1)**3)
    b = (k+1)//2
    assert not r and all(q[i] == q[2*b-i] for i in range(b))
    h = fmpz_poly([q[b]])
    prev, cur = fmpz_poly([2]), X
    for j in range(1, b+1):
        h += cur*q[b+j]
        prev, cur = cur, X*cur-prev
    return h


def certificate(h):
    # If h has a factor of degree r <= deg(h)/2 over Q, every good
    # reduction has a subcollection of irreducible factors of degree r.
    n = h.degree()
    candidates = ((1 << (n//2+1))-1) ^ 1
    used = []
    for p in primerange(2, 300):
        if int(h[n]) % p == 0:
            continue
        f = nmod_poly([int(z) % p for z in h.coeffs()], p)
        factors = f.factor()[1]
        if any(e > 1 for _, e in factors):
            continue
        possible = 1
        for g, _ in factors:
            possible |= possible << g.degree()
        if (candidates & possible) != candidates:
            used.append(p)
        candidates &= possible
        if not candidates:
            return used
    raise ArithmeticError('inconclusive')


if __name__ == '__main__':
    orders = range(1025, 20001, 2)
    passing = sum(sufficient(k) for k in orders)
    print('criterion passes', passing, 'misses', len(orders)-passing)
    for k in range(3, 302, 2):
        q = (k*(X**(k+4)-1)-(k+4)*(X**(k+2)-X**2))//((X-1)**3)
        assert [(g.degree(), e) for g, e in q.factor()[1]] == [(k+1, 1)]
    for k in (3, 5, 7, 9, 11, 13, 15, 25, 35, 45, 105, 225, 1025, 1027, 1031, 1033, 1111):
        print(k, sufficient(k), certificate(descent(k)), flush=True)
