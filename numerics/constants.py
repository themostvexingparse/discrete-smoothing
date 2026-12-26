"""The sharp constants C(k, n, j), computed from the equal-peak form of the theorem.

F(t) = t^k (1-t)^(2e) prod (t - y_i)^h has m + 1 peaks on [0, 1]. The roots y_i are moved by
Newton's method until all peaks have the same height L. Then C = 2^k sqrt(L) / prod(y_i)^(h/2).
The working precision is 50 digits. These are numerical values without certified error bounds.

    python numerics/constants.py              both tables, rounded to 12 places
    python numerics/constants.py k n j        one constant, 40 digits
"""
import sys

from mpmath import cos, exp, fabs, log, lu_solve, matrix, mp, mpf, nstr, pi

mp.dps = 50


def peaks(k, e, h, y):
    """Positions of the m + 1 peaks: the zeros of F'/F between neighbouring zeros of F, and t = 1 if e = 0."""
    def slope(t):
        return k / t + (2 * e / (t - 1) if e else 0) + sum(h / (t - a) for a in y)

    zeros = [mpf(0), *y] + ([mpf(1)] if e else [])
    found = []
    for lo, hi in zip(zeros, zeros[1:]):
        for _ in range(170):
            mid = (lo + hi) / 2
            if slope(mid) > 0:
                lo = mid
            else:
                hi = mid
        found.append((lo + hi) / 2)
    return found if e else found + [mpf(1)]


def constant(k, n, j):
    """C(k, n, j) for order k >= 1, width n >= 0 and class j = 1 or 2."""
    m, h, e = (n, 2, 0) if j == 1 else (n // 2, 4, n % 2)

    def heights(y):
        p = peaks(k, e, h, y)
        return p, [k * log(t) + (2 * e * log(1 - t) if e else 0)
                   + h * sum(log(fabs(t - a)) for a in y) for t in p]

    y = [(1 - cos((i + mpf(1) / 2 + mpf(k) / (2 * h)) * pi / (m + mpf(k) / h + mpf(e) / 2))) / 2
         for i in range(m)]
    for _ in range(200 if m else 0):
        p, g = heights(y)
        # a peak's own movement has no first-order effect on its height
        jac = matrix(m, m)
        for r in range(m):
            for c in range(m):
                jac[r, c] = h / (p[r + 1] - y[c]) - h / (p[r] - y[c])
        step = lu_solve(jac, matrix([g[r + 1] - g[r] for r in range(m)]))
        scale = mpf(1)
        while True:
            new = [a + scale * b for a, b in zip(y, step)]
            if all(0 < a < 1 for a in new) and all(a < b for a, b in zip(new, new[1:])):
                break
            scale /= 2
        y = new
        if max(fabs(b) for b in step) < mpf(10) ** -46:
            break
    _, g = heights(y)
    if max(g) - min(g) > mpf(10) ** -40:
        raise ArithmeticError(f"the peaks are not equal for k={k}, n={n}, j={j}")
    q0 = mpf(1)
    for a in y:
        q0 *= a
    return mpf(2) ** k * exp(g[0] / 2) / q0 ** (h // 2)


def main():
    if len(sys.argv) == 4:
        print(nstr(constant(*map(int, sys.argv[1:])), 40))
        return
    for j, orders in ((1, range(1, 7)), (2, (1, 2, 3, 4, 5, 6, 8))):
        print(f"class {j}, columns n = 0..5")
        for k in orders:
            row = (mp.nint(constant(k, n, j) * 10 ** 12) for n in range(6))
            print(f"  k={k} ", *(f"{int(v) // 10 ** 12}.{int(v) % 10 ** 12:012d}" for v in row))


if __name__ == "__main__":
    main()
