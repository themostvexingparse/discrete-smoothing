"""E_1(a) for real a > 0 from the finite problem, as an independent check of open-questions/01-limit.md.

For width n, P of degree n with P(0) = 1 and all n + 1 peaks of t^(a/2) |P(t)| on [0, 1] equal
(Newton on the zeros of P, double precision). Then (n + a/2)^a 2^a max t^(a/2)|P| decreases to
E_1(a) (Theorem A), and Richardson extrapolation in (n + a/2)^(-2) over n = 10, 20, 40, 80
accelerates it. For integer a (class 1) the expansion in powers of (n + a/2)^(-2) is proven in
open-questions/09-first-correction.md; for other exponents a it is NOT proven, and the extrapolated
values for those a are guesses. For a = 2, 3, 4, 5 they agree with the limit equations.
For half-integer a this gives the class 2 limits for odd k: lim n^k C(k, n, 2) = 2^k E_1(k/2)^2.

    python numerics/limit_real_exponent.py      (about 2 seconds)
"""
import numpy as np


def scaled_constant(a, n):
    y = (1 - np.cos((np.arange(n) + .5 + a / 4) * np.pi / (n + a / 2))) / 2
    for _ in range(80):
        z = np.concatenate([[0.0], y])
        lo, hi = z[:-1].copy(), z[1:].copy()
        for _ in range(75):
            m = (lo + hi) / 2
            s = a / m + (2 / (m[:, None] - y[None, :])).sum(1)
            lo, hi = np.where(s > 0, m, lo), np.where(s > 0, hi, m)
        p = np.concatenate([(lo + hi) / 2, [1.0]])
        g = a * np.log(p) + 2 * np.log(np.abs(p[:, None] - y[None, :])).sum(1)
        A = 2 / (p[:, None] - y[None, :])
        step = np.linalg.solve(A[1:] - A[:-1], g[1:] - g[:-1])
        scale = 1.0
        while True:
            new = y + scale * step
            if new[0] > 0 and new[-1] < 1 and np.all(np.diff(new) > 0):
                break
            scale /= 2
        y = new
        if np.max(np.abs(step / y)) < 1e-15:
            break
    # (n + a/2)^a * 2^a * sqrt(L) / prod(y), the common peak height being L = exp(g)
    return float(np.exp(a * np.log(2 * n + a) + g.mean() / 2 - np.log(y).sum()))


def main():
    ns = [10, 20, 40, 80]
    for a in (.5, 1.5, 2, 2.5, 3, 3.5, 4, 5):
        T = [scaled_constant(a, n) for n in ns]
        h = [1 / (n + a / 2) ** 2 for n in ns]
        raw = T[-1]
        for r in range(1, len(T)):
            T = [(T[i + 1] * h[i] - T[i] * h[i + r]) / (h[i] - h[i + r]) for i in range(len(T) - 1)]
        print(f"a={a:<4} n=80: {raw:.13f}  extrapolated: {T[0]:.13f}   2^(2a) E^2 = {4 ** a * T[0] ** 2:.10f}")


if __name__ == "__main__":
    main()
