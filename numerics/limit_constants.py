"""The limit constants E_1(k) = lim n^k C(k, n, 1) for integer k, from the limit equations.

See open-questions/01-limit.md, Theorem D. Unknowns: the k - 1 lower coefficients of the monic
polynomial W(X) = w_0 + w_1 X + ... + X^(k-1). The power series D(X) = sum d_j X^j with d_0 = k is
determined by w through

    sum_{i=0}^{k-1} (2s - i) w_i d_{s-i} + d_{s-k}/(2s - k) = 0   (s >= 1; d_j = 0 for j < 0),

and the extremal w is the one for which D is entire (of exponential type in x = sqrt(X)). The
entire solution is the minimal solution of this recurrence, computed by backward recurrence from
a large index M (Miller's method); Newton's method adjusts w until the k - 1 equations s = 1..k-1
hold. The start comes from the finite problem at width n = 8. Then E_1(k) = k sqrt(w_0).

This is a numerical method without certified error bounds. The answers were compared with
independent values: the finite problem extrapolated from n = 80, the elliptic formula of
Corollary 2.5 of the paper (k = 4), and Remark 1.8 of Gaitan-Garzon-Madrid (k = 3).

    python numerics/limit_constants.py            k = 1..10, 25 digits
    python numerics/limit_constants.py k digits   one value
"""
import sys

from mpmath import cos, fabs, log, lu_solve, matrix, mp, mpf, nstr, pi, sqrt


def start(k, n):
    """w from the finite problem of width n: equal peaks of t^k Q(t)^2, then N^2 (F - L) = D^2 V."""
    mp.dps, old = 25, mp.dps
    N = 2 * n + k
    y = [(1 - cos((i + mpf(1) / 2 + mpf(k) / 4) * pi / (n + mpf(k) / 2))) / 2 for i in range(n)]
    for _ in range(60):
        zeros, p = [mpf(0), *y], []
        for lo, hi in zip(zeros, zeros[1:]):
            for _ in range(70):
                mid = (lo + hi) / 2
                if k / mid + sum(2 / (mid - a) for a in y) > 0:
                    lo = mid
                else:
                    hi = mid
            p.append((lo + hi) / 2)
        p.append(mpf(1))
        g = [k * log(t) + 2 * sum(log(fabs(t - a)) for a in y) for t in p]
        jac = matrix(n, n)
        for r in range(n):
            for q in range(n):
                jac[r, q] = 2 / (p[r + 1] - y[q]) - 2 / (p[r] - y[q])
        step = lu_solve(jac, matrix([g[r + 1] - g[r] for r in range(n)]))
        scale = mpf(1)
        while True:
            new = [a + scale * b for a, b in zip(y, step)]
            if all(0 < a < 1 for a in new) and all(a < b for a, b in zip(new, new[1:])):
                break
            scale /= 2
        y = new
        if max(fabs(b) for b in step) < mpf(10) ** -18:
            break
    Q = [mpf(1)]
    for a in y:
        Q = [u - a * v for u, v in zip(Q + [0], [0] + Q)]

    def mul(A, B):
        return [sum(A[i] * B[r - i] for i in range(len(A)) if 0 <= r - i < len(B))
                for r in range(len(A) + len(B) - 1)]

    F = mul(Q, Q) + [mpf(0)] * k
    D = [(N - 2 * i) * q for i, q in enumerate(Q)]
    D2 = mul(D, D)
    R, V = [N * N * f for f in F], []
    for r in range(k + 1):
        v = R[r] / D2[0]
        V.append(v)
        for i, d in enumerate(D2):
            R[r + i] -= v * d
    U, acc = [], mpf(0)
    for v in V[:-1]:
        acc += v
        U.append(acc)          # V/(t - 1), coefficients from the top
    w = [U[k - 1 - i] * mpf(N) ** (2 * (k - 1 - i)) for i in range(k)]
    mp.dps = old
    return w[:k - 1]


def series(k, w, M):
    """Minimal solution d_0..d_M of the recurrence (unnormalized), by backward recurrence."""
    w = list(w) + [mpf(1)]
    d = {M + i: mpf(0) for i in range(1, k + 1)}
    d[M] = mpf(1)
    for s in range(M + k - 1, k - 1, -1):
        if s - k < M:
            d[s - k] = -(2 * s - k) * sum((2 * s - i) * w[i] * d[s - i] for i in range(k))
    return w, d


def residual(k, w, M):
    w, d = series(k, w, M)
    return [sum((2 * s - i) * w[i] * d[s - i] for i in range(k) if s - i >= 0) / d[0]
            for s in range(1, k)]


def solve(k, digits=30, n0=8):
    """Returns (w_0..w_{k-2}, E_1(k))."""
    if k == 1:
        return [], mpf(1)
    mp.dps = digits + 15
    w = start(k, n0)
    M = int(20 + digits * 0.8 + 4 * k)
    for _ in range(40):
        r = residual(k, w, M)
        jac = matrix(k - 1, k - 1)
        for q in range(k - 1):
            h = (fabs(w[q]) + 1) * mpf(10) ** (-(digits + 15) // 2)
            u = list(w)
            u[q] += h
            r2 = residual(k, u, M)
            for i in range(k - 1):
                jac[i, q] = (r2[i] - r[i]) / h
        step = lu_solve(jac, matrix(r))
        w = [a - b for a, b in zip(w, step)]
        if max(fabs(step[i]) / (1 + fabs(w[i])) for i in range(k - 1)) < mpf(10) ** -digits:
            return w, k * sqrt(w[0])
    raise ArithmeticError(f"no convergence for k={k}")


def main():
    if len(sys.argv) == 3:
        k, digits = map(int, sys.argv[1:])
        print(nstr(solve(k, digits)[1], digits))
        return
    for k in range(1, 11):
        E = solve(k, 30)[1]
        print(f"k={k:2d}  E_1(k) = {nstr(E, 25):>32}   class 2, order 2k: 4^k E_1(k)^2 = {nstr(4 ** k * E ** 2, 20)}")


if __name__ == "__main__":
    main()
