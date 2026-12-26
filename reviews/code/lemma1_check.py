# Numerical test of 09 Lemma 1 (review): with Phi(z) = z^k P(z^2/N^2), N = 2n+k, E = N^k M,
# R(z) = z^{2k-2}(E^2 - Phi^2) / (Phi'^2 (1 - eps z^2)), eps = 1/N^2, should be W(z^2)
# with W monic of degree k-1 and E = k sqrt(W(0)).
import sys
import mpmath as mp
from remez_finite import remez, P_val

mp.mp.dps = 40
k = int(sys.argv[1]); n = int(sys.argv[2])
M, coef, ext = remez(k, n)
N = 2 * n + k
E = mp.mpf(N) ** k * M
eps = mp.mpf(1) / N**2


def Phi(z):
    return z**k * P_val(coef, z**2 / N**2)


def dPhi(z):
    return mp.diff(Phi, z)


zs = [mp.mpf(1) + mp.mpf(j) / 3 for j in range(1, k + 4)]
zs = [z for z in zs if z < N * 0.9][: k + 3]
rows = []
for z in zs:
    R = z**(2 * k - 2) * (E**2 - Phi(z)**2) / (dPhi(z)**2 * (1 - eps * z**2))
    rows.append((z**2, R))
m = len(rows)
A = mp.matrix(m, k - 1)
b = mp.matrix(m, 1)
for i, (X, R) in enumerate(rows):
    for j in range(k - 1):
        A[i, j] = X**j
    b[i] = R - X**(k - 1)
sol = mp.qr_solve(A, b)[0]
resid = max(abs(sum(sol[j] * X**j for j in range(k - 1)) + X**(k - 1) - R) for X, R in rows)
W0 = sol[0] if k > 1 else mp.mpf(1)
print("k=%d n=%d E=%s  E/(k*sqrt(W(0)))-1 = %s  max residual of monic fit = %s" % (
    k, n, mp.nstr(E, 15), mp.nstr(E / (k * mp.sqrt(W0)) - 1, 3), mp.nstr(resid, 3)))
print("  coefficients w_j:", [mp.nstr(sol[j], 10) for j in range(k - 1)])
