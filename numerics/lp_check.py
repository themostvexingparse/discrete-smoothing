"""The sharp constants by linear programming, independent of the equal-peak equations.

By Lemma 3.1 of the paper, C_{k,n,j} = min over P (degree <= n, P(0) = 1, and P >= 0 on [0,1] for
j = 2) of 2^k max_{t in [0,1]} t^{k/2} |P(t)|. With t = (1 - cos s)/2 and P written in the basis
cos(r s), the constraints on a grid of s are linear.

- LOWER value: the linear program on a grid of 3001 points. Fewer constraints than the true problem,
  so its value is at most C_{k,n,j}, up to the solver tolerance.
- UPPER value: its solution, made admissible (for j = 2 lifted by its most negative grid value) and
  then measured on a grid of 200001 points. This is a numerical upper estimate, not a certified bound:
  a finer grid could find a slightly higher maximum.

The script compares both with numerics/constants.py for k <= 10, n <= 6, both classes, and prints the
largest relative distance per class: that is the real accuracy of this check.

    python numerics/lp_check.py        (about 30 seconds)
"""
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parent))
import constants  # noqa: E402

COARSE, FINE = 3001, 200001


def lp_values(k, n, j):
    s = np.linspace(0, np.pi, COARSE)
    T = np.cos(np.outer(s, np.arange(n + 1)))
    w = 2.0 ** k * ((1 - np.cos(s)) / 2) ** (k / 2)
    one = -np.ones((COARSE, 1))
    rows = [np.hstack([w[:, None] * T, one]), np.hstack([-w[:, None] * T, one])]
    if j == 2:
        rows.append(np.hstack([-T, 0 * one]))
    A = np.vstack(rows)
    res = linprog(np.r_[np.zeros(n + 1), 1.0], A_ub=A, b_ub=np.zeros(len(A)),
                  A_eq=[np.r_[np.ones(n + 1), 0.0]], b_eq=[1.0], bounds=[(None, None)] * (n + 2),
                  method="highs", options={"primal_feasibility_tolerance": 1e-10,
                                           "dual_feasibility_tolerance": 1e-10})
    assert res.status == 0, res.message
    lower = res.x[-1]
    fine = np.linspace(0, np.pi, FINE)
    P = np.cos(np.outer(fine, np.arange(n + 1))) @ res.x[:-1]
    if j == 2:
        d = max(0.0, -P.min())
        P = (P + d) / (1 + d)
    upper = (2.0 ** k * ((1 - np.cos(fine)) / 2) ** (k / 2) * np.abs(P)).max()
    return lower, upper


def main():
    worst = {1: [0.0, 0.0], 2: [0.0, 0.0]}
    wrong = []
    for j in (1, 2):
        for k in range(1, 11):
            for n in range(0, 7):
                C = float(constants.constant(k, n, j))
                lo, up = lp_values(k, n, j)
                worst[j][0] = max(worst[j][0], (C - lo) / C)
                worst[j][1] = max(worst[j][1], (up - C) / C)
                if lo > C * (1 + 1e-8) or up < C * (1 - 1e-8):
                    wrong.append((k, n, j, lo, C, up))
    for j in (1, 2):
        print(f"class {j}: 70 cases; constants.py lies above the LP value by at most a relative "
              f"{worst[j][0]:.1e} and below the measured admissible polynomial by at most {worst[j][1]:.1e}")
    print("cases on the wrong side:", wrong or "none")
    assert not wrong


if __name__ == "__main__":
    main()
