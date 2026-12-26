"""The elliptic-function formulas for order 4 (class 1) and order 8 (class 2) against constants.py.

For M = n + 2, mu = 1 (order 4) or M = n + 4, mu = 2 (order 8) the modulus is found from the
phase integral equation, and the closed formula is compared with the equal-peak value. The
working precision is 50 digits. A numerical comparison, not a proof.

    python numerics/elliptic.py
"""
from mpmath import ellipe, ellipfun, ellipk, findroot, mp, mpf, nstr, pi, quad, sqrt

from constants import constant

mp.dps = 50


def parameters(M, mu, k):
    """(c, gamma, eps) for the modulus k."""
    m = k * k
    K, E = ellipk(m), ellipe(m)
    a = mu * K / M
    s, c, d = (mp.re(ellipfun(name, 2 * a, m)) for name in ("sn", "cn", "dn"))
    zeta = quad(lambda u: mp.re(ellipfun("dn", u, m)) ** 2, [0, a]) - E / K * a
    return 1 + (c - 1 + 2 * s * zeta) / d, c / d ** 2, k * sqrt(1 - m) * s ** 2 / d ** 2


def phase(M, mu, k):
    """M times the integral of (x - c) / sqrt(-G(x)) from c to 1, with x = 1 - v^2; zero if c >= 1."""
    c, g, e = parameters(M, mu, k)
    if c >= 1:
        return mpf(0)
    end = sqrt(1 - c)
    return M * quad(lambda v: 2 * (1 - v * v - c) / sqrt((2 - v * v) * ((1 - v * v - g) ** 2 + e * e)),
                    [0, end / 2, end])


def modulus(M, mu):
    """The modulus where the phase is mu * pi / 2: first by halving, then by the secant method."""
    lo, hi = mpf("0.01"), mpf("0.99")
    for _ in range(9):
        mid = (lo + hi) / 2
        if phase(M, mu, mid) > mu * pi / 2:
            lo = mid
        else:
            hi = mid
    return findroot(lambda k: phase(M, mu, k) - mu * pi / 2, (lo, hi), solver="secant", tol=mpf(10) ** -90)


def main():
    for n in range(1, 6):
        c, g, e = parameters(n + 2, 1, modulus(n + 2, 1))
        four = mpf(32) / (n + 2) * sqrt((1 - c) / (1 + c) ** 3 * ((c - g) ** 2 + e * e))
        c, g, e = parameters(n + 4, 2, modulus(n + 4, 2))
        eight = mpf(4096) / (n + 4) ** 2 * (1 - c) / (1 + c) ** 3 * ((c - g) ** 2 + e * e)
        print(f"n={n}  order 4: {nstr(four, 20)}, difference {nstr(four - constant(4, n, 1), 2)}"
              f"   order 8: {nstr(eight, 20)}, difference {nstr(eight - constant(8, n, 2), 2)}", flush=True)


if __name__ == "__main__":
    main()
