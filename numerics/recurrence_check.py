"""Corollary 2.2 of the paper: the (k-1)-unknown recurrence, solved for k = 5, 6 and n = 1..10.

Unknowns v_1..v_{k-1}; v_0 = 1, v_k = -(v_0 + ... + v_{k-1}), N = 2n + k, q_0 = 1,
    T_r = sum_{i+j=r, 0<=i<=n, 1<=j<=k} (N-2i-j)(N-2i) q_i v_j,   q_r = T_r / (4r(N-r))  (1 <= r <= n),
equations T_{n+1} = ... = T_{n+k-1} = 0, and the root rule: Q_v = sum q_i t^(n-i) has n distinct roots
in (0,1). Then C_{k,n,1} = 2^k k/(2n+k) sqrt(-v_k).

The solution is found by Newton's method from a perturbed starting point: the solution from
numerics/constants.py, each coordinate multiplied by (1 + 10^-6 u) with u random in [-1, 1]. So this
test shows that the recurrence system pins down the same constant to full working precision and that
the root rule holds there; it does not find the solution without help.

The system has binom(n+k-1, n) complex solutions (Proposition 5.1), 1001 for k = 5, n = 10, and they
crowd together as n grows. With the rougher perturbation 10^-3 Newton reaches, at k = 5, n = 10, a
different solution of the equations; it fails the root rule and gives a different number, as the
selection rule of Corollary 2.2 says it must. The script also runs that case and checks exactly this.

    python numerics/recurrence_check.py      (a few seconds)
"""
import random
import sys
from pathlib import Path

from mpmath import mp, mpf, matrix, lu_solve, polyroots, sqrt, fabs, nstr

sys.path.insert(0, str(Path(__file__).resolve().parent))
import constants  # noqa: E402

mp.dps = 50


def recurrence(k, n, v):
    N = 2 * n + k
    vv = [mpf(1)] + list(v)
    vv.append(-sum(vv))
    q = [mpf(1)]
    T = {}
    for r in range(1, n + k):
        T[r] = sum((N - 2 * i - (r - i)) * (N - 2 * i) * q[i] * vv[r - i]
                   for i in range(max(0, r - k), min(n, r - 1) + 1))
        if r <= n:
            q.append(T[r] / (4 * r * (N - r)))
    return [T[r] for r in range(n + 1, n + k)], q, vv[k]


def start(k, n):
    """v from the equal-peak polynomial: V = N^2 H with F = t^k Q^2, D = kQ + 2tQ'."""
    keep = {}
    real = constants.peaks

    def spy(a, b, c, y):
        keep["y"] = list(y)
        return real(a, b, c, y)

    constants.peaks = spy
    constants.constant(k, n, 1)
    constants.peaks = real
    Q = [mpf(1)]
    for y in keep["y"]:
        Q = [a - y * b for a, b in zip(Q + [0], [0] + Q)]   # coefficients from the top
    N = 2 * n + k

    def mul(A, B):
        return [sum(A[i] * B[r - i] for i in range(len(A)) if 0 <= r - i < len(B))
                for r in range(len(A) + len(B) - 1)]
    F = mul(Q, Q) + [mpf(0)] * k
    D = [(N - 2 * i) * c for i, c in enumerate(Q)]
    D2, R, V = mul(D, D), [N * N * f for f in F], []
    for r in range(k + 1):
        c = R[r] / D2[0]
        V.append(c)
        for i, d in enumerate(D2):
            R[r + i] -= c * d
    return V[1:k]


def solve(k, n, rng, size=mpf(10) ** -6):
    v = [c * (1 + mpf(rng.uniform(-1, 1)) * size) for c in start(k, n)]
    for _ in range(60):
        f, _, _ = recurrence(k, n, v)
        J = matrix(k - 1, k - 1)
        for c in range(k - 1):
            h = mpf(10) ** -30 * max(1, fabs(v[c]))
            w = list(v)
            w[c] += h
            g, _, _ = recurrence(k, n, w)
            for r in range(k - 1):
                J[r, c] = (g[r] - f[r]) / h
        step = lu_solve(J, matrix([-x for x in f]))
        v = [a + b for a, b in zip(v, step)]
        if max(fabs(x) for x in step) < mpf(10) ** -40 * max(fabs(x) for x in v):
            break
    f, q, vk = recurrence(k, n, v)
    roots = polyroots(q, maxsteps=500, extraprec=500)
    rule = all(fabs(z.imag) < mpf(10) ** -30 and 0 < z.real < 1 for z in roots)
    return 2 ** k * k / mpf(2 * n + k) * sqrt(-vk), rule, max(fabs(x) for x in f)


def main():
    rng = random.Random(1)
    worst = 0
    for k in (5, 6):
        for n in range(1, 11):
            C, rule, res = solve(k, n, rng)
            ref = constants.constant(k, n, 1)
            rel = fabs(C - ref) / ref
            worst = max(worst, rel)
            print(f"k={k} n={n:2d}: C = {nstr(C, 20)}  root rule {rule}  residual {nstr(res, 3)}  "
                  f"relative difference to constants.py {nstr(rel, 3)}")
            assert rule and rel < mpf(10) ** -35
    print("largest relative difference:", nstr(worst, 3))
    # The rough start of the docstring: another solution of the system, rejected by the root rule.
    # Same random draws as a run with this size for k = 5, n = 1..10 (four draws per start).
    rough = random.Random(1)
    for _ in range(36):
        rough.uniform(-1, 1)
    C, rule, res = solve(5, 10, rough, mpf(10) ** -3)
    ref = constants.constant(5, 10, 1)
    print(f"k=5 n=10 from a start rounded by 10^-3: residual {nstr(res, 3)}, root rule {rule}, "
          f"C = {nstr(C, 12)} against {nstr(ref, 12)}")
    assert res < mpf(10) ** -40 and (rule == (fabs(C - ref) < mpf(10) ** -30 * ref))


if __name__ == "__main__":
    main()
