"""Second-order coefficient c2 in (n+k/2)^k C(k,n,1) = E (1 + c1 eps + c2 eps^2 + ...), eps = (2n+k)^-2.

See open-questions/09-first-correction.md, Section 7. P2 = thetaddot * sqrt(W(z^2)) is meromorphic with simple poles
at the roots beta of W(z^2), residue -beta^(k-3) W1(beta^2)^2 / (8 W'(beta^2)^2), and vanishes to order k at 0.
Unknowns: the polynomial part of P2 (degree <= k+4) and W2 = w''(0) (degree <= k-2), linked by
    W2(z^2) = -2 z^(1-k) [W P2' - z W'(z^2) P2] + 2 [(3/4) W1^2/W - (1/2) z^2 W1 + (3/4) z^4 W]   (W, W1 at z^2).
Solved by least squares at sample points (the system has full rank). Then c2 = E''(0)/(2E), E = k sqrt(w0(eps)).
A numerical method without error bounds. The direct fit from the finite problem, for comparison, is in 09, Section 7.

    python numerics/second_order_correction.py      (a few seconds)
"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(__file__))
import limit_constants as L  # noqa: E402


def c2(k):
    w, _ = L.solve(k, 25)
    w = [float(x) for x in w] + [1.0]
    wk = w[k - 2]
    Wp = np.polynomial.Polynomial(w)
    dW = Wp.deriv()
    X = np.polynomial.Polynomial([0, 1])
    W1 = (X * (X - wk) * dW - ((k - 1) * X - k * wk) * Wp) / 3
    rX = Wp.roots().astype(complex)
    betas = np.concatenate([np.sqrt(rX), -np.sqrt(rX)])
    res = [-(b ** (k - 3)) * W1(b * b) ** 2 / (8 * dW(b * b) ** 2) for b in betas]
    zs = np.exp(1j * np.linspace(0.1, 2 * np.pi - 0.2, 60)) * np.linspace(0.6, 3.0, 60)
    zs = zs[np.min(np.abs(zs[:, None] - betas[None, :]), axis=1) > 0.3]
    nP, nW = k + 5, k - 1
    rows, rhs = [], []
    for z in zs:
        Wz, dWz, W1z = Wp(z * z), dW(z * z), W1(z * z)
        pole = sum(r / (z - b) for r, b in zip(res, betas))
        dpole = sum(-r / (z - b) ** 2 for r, b in zip(res, betas))
        row = [2 * z ** (1 - k) * (Wz * (j * z ** (j - 1) if j else 0) - z * dWz * z ** j) for j in range(nP)]
        row += [(z * z) ** i for i in range(nW)]
        rows.append(row)
        rhs.append(2 * (0.75 * W1z ** 2 / Wz - 0.5 * z * z * W1z + 0.75 * z ** 4 * Wz)
                   - 2 * z ** (1 - k) * (Wz * dpole - z * dWz * pole))
    for j in range(k):  # P2 = O(z^k) at 0
        row = [0.0] * (nP + nW)
        row[j] = 1.0
        rows.append(row)
        rhs.append(sum(r * b ** (-j - 1) for r, b in zip(res, betas)))
    A, B = np.array(rows), np.array(rhs)
    sol, _, rank, _ = np.linalg.lstsq(A, B, rcond=None)
    assert rank == nP + nW
    w0, w0p, w0pp = w[0], W1(0), sol[nP].real
    e1 = w0p / (2 * w0)
    e2 = w0pp / (2 * w0) - w0p ** 2 / (2 * w0 ** 2) + e1 ** 2
    return k * wk / 6, e2 / 2


if __name__ == "__main__":
    for k in (2, 3, 4, 5):
        a, b = c2(k)
        print(f"k={k}  c1 = {a:.10f}  c2 = {b:.10f}")
    print("k=2 exact: c1 = pi^2/12 =", np.pi ** 2 / 12, " c2 = pi^4/120 =", np.pi ** 4 / 120)
