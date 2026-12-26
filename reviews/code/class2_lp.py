# Class 2 check (review): min over P of degree <= n in t, P >= 0 on [0,1], P(0) = 1,
# of max_t t^{k/2} P(t), times 2^k, by an LP on a grid (scipy HiGHS).
# Compared with the closed form 64 tan^2(pi/(2n+4)) / (n+2)^2 of note 10 (k = 4, a = 2).
import numpy as np
from scipy.optimize import linprog


def C2(k, n, G=6000):
    t = (1 - np.cos(np.pi * np.arange(G + 1) / G)) / 2
    t = t[t > 0]
    V = np.vander(t, n + 1, increasing=True)
    w = t ** (k / 2)
    c = np.zeros(n + 2)
    c[-1] = 1
    A_ub = np.vstack([
        np.hstack([w[:, None] * V, -np.ones((len(t), 1))]),   # w P - delta <= 0
        np.hstack([-V, np.zeros((len(t), 1))]),               # -P <= 0
    ])
    b_ub = np.zeros(A_ub.shape[0])
    A_eq = np.zeros((1, n + 2))
    A_eq[0, 0] = 1  # P(0) = a_0 = 1
    bounds = [(None, None)] * (n + 1) + [(0, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[1.0], bounds=bounds, method="highs")
    return (2 ** k) * res.fun


if __name__ == "__main__":
    for n in [1, 2, 3, 4, 5]:
        num = C2(4, n)
        closed = 64 * np.tan(np.pi / (2 * n + 4)) ** 2 / (n + 2) ** 2
        print("k=4 class2 n=%d LP=%.7f closed=%.7f" % (n, num, closed))
