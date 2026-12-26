"""Independent Remez solver for the finite problem of 01/09 (written for the review).

M(k, n) = min over real P of degree <= n with P(0) = 1 of  max_{0<=t<=1} t^{k/2} |P(t)|.
Then C_{k,n,1} = 2^k M(k,n), and E_nu := (2n+k)^k M(k,n) with N = 2n+k.
Nothing is imported from numerics/.

Basis: Chebyshev polynomials T_j(2t-1), j = 0..n, so P(t) = sum a_j T_j(2t-1).
Constraint P(0) = sum a_j (-1)^j = 1.
Reference: n+2 unknowns (a_0..a_n, h), equations w(x_i) P(x_i) = (-1)^i h at n+1
reference points x_i, plus the constraint.  Exchange by local maxima of |w P|.
"""
import sys
import mpmath as mp

mp.mp.dps = 45


def cheb_T(n, s):
    # T_0..T_n at s via recurrence
    T = [mp.mpf(1), s]
    for j in range(2, n + 1):
        T.append(2 * s * T[-1] - T[-2])
    return T[: n + 1]


def weight(k, t):
    return t ** (mp.mpf(k) / 2)


def P_val(coef, t):
    s = 2 * t - 1
    n = len(coef) - 1
    T = cheb_T(n, s)
    return mp.fsum(c * Tj for c, Tj in zip(coef, T))


def err(k, coef, t):
    return weight(k, t) * P_val(coef, t)


def solve_reference(k, n, xs):
    m = n + 2
    A = mp.matrix(m, m)
    b = mp.matrix(m, 1)
    for i, x in enumerate(xs):
        T = cheb_T(n, 2 * x - 1)
        wx = weight(k, x)
        for j in range(n + 1):
            A[i, j] = wx * T[j]
        A[i, n + 1] = -((-1) ** i)
    for j in range(n + 1):
        A[n + 1, j] = (-1) ** j
    b[n + 1] = 1
    sol = mp.lu_solve(A, b)
    coef = [sol[j] for j in range(n + 1)]
    h = sol[n + 1]
    return coef, h


def golden_max(f, lo, hi, iters=200):
    # maximize |f| on [lo, hi] (unimodal assumed inside bracket)
    gr = (mp.sqrt(5) - 1) / 2
    a, b = lo, hi
    c = b - gr * (b - a)
    d = a + gr * (b - a)
    fc, fd = abs(f(c)), abs(f(d))
    for _ in range(iters):
        if fc > fd:
            b, d, fd = d, c, fc
            c = b - gr * (b - a)
            fc = abs(f(c))
        else:
            a, c, fc = c, d, fd
            d = a + gr * (b - a)
            fd = abs(f(d))
        if b - a < mp.mpf(10) ** (-30):
            break
    x = (a + b) / 2
    return x, abs(f(x))


def extrema(k, coef, n, grid_size):
    f = lambda t: err(k, coef, t)
    # grid in t, dense near 0 and 1 (Chebyshev-like)
    grid = [(1 - mp.cos(mp.pi * i / grid_size)) / 2 for i in range(grid_size + 1)]
    grid = [g for g in grid if g > 0]
    vals = [f(g) for g in grid]
    pts = []
    L = len(grid)
    for i in range(L):
        v = abs(vals[i])
        left = abs(vals[i - 1]) if i > 0 else -1
        right = abs(vals[i + 1]) if i < L - 1 else -1
        if v >= left and v >= right:
            lo = grid[i - 1] if i > 0 else grid[i] / 2
            hi = grid[i + 1] if i < L - 1 else grid[i]
            if i == L - 1:
                # endpoint t = 1 candidate
                pts.append((grid[i], vals[i]))
                continue
            x, _ = golden_max(f, lo, hi)
            pts.append((x, f(x)))
    # dedupe
    pts.sort(key=lambda p: p[0])
    out = []
    for x, v in pts:
        if out and abs(out[-1][0] - x) < mp.mpf(10) ** (-25):
            continue
        out.append((x, v))
    return out


def select_reference(ext, n):
    """Keep an alternating set of n+2 extrema with the largest values (standard exchange)."""
    # merge consecutive same-sign extrema keeping the larger |value|
    alt = []
    for x, v in ext:
        if alt and mp.sign(alt[-1][1]) == mp.sign(v):
            if abs(v) > abs(alt[-1][1]):
                alt[-1] = (x, v)
        else:
            alt.append((x, v))
    while len(alt) > n + 2:
        # drop the smaller end
        if abs(alt[0][1]) < abs(alt[-1][1]):
            alt.pop(0)
        else:
            alt.pop()
    return alt


def remez(k, n, maxit=60, verbose=False):
    # initial reference: n+2 points in (0,1]
    xs = [(1 - mp.cos(mp.pi * (i + 1) / (n + 2.5))) / 2 for i in range(n + 1)]
    xs = sorted(xs)
    coef = None
    for it in range(maxit):
        if len(xs) < n + 1:
            raise RuntimeError("bad reference")
        # use n+1 reference points for the system: we solve with n+1 points + constraint
        coef, h = solve_reference(k, n, xs[: n + 1])
        ext = extrema(k, coef, n, grid_size=max(40 * n, 400))
        ext = select_reference(ext, n)
        M = max(abs(v) for _, v in ext)
        if verbose:
            print("it", it, "h", mp.nstr(abs(h), 25), "max", mp.nstr(M, 25))
        if abs(M - abs(h)) <= mp.mpf(10) ** (-32) * M:
            return abs(h), coef, ext
        # new reference: the n+1 extrema with alternating sign, keep largest
        ext_sorted = ext
        if len(ext_sorted) >= n + 1:
            # choose n+1 consecutive alternating extrema maximising min |value|
            best = None
            for s0 in range(0, len(ext_sorted) - n):
                window = ext_sorted[s0 : s0 + n + 1]
                m_ = min(abs(v) for _, v in window)
                if best is None or m_ > best[0]:
                    best = (m_, window)
            xs = [x for x, _ in best[1]]
        else:
            raise RuntimeError("too few extrema")
    return abs(h), coef, ext


if __name__ == "__main__":
    k = int(sys.argv[1])
    n = int(sys.argv[2])
    M, coef, ext = remez(k, n, verbose=False)
    N = 2 * n + k
    E = mp.mpf(N) ** k * M
    print(k, n, mp.nstr(M, 30), mp.nstr(E, 30))
