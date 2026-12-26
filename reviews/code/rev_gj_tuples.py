"""Reviewer's brute-force check of the Goulden-Jackson count used in note 04.

Claim tested (for finite fibres j with cycle types lambda_j, minimal case
sum_j (b - l_j) = b - 1, product fixed to a full b-cycle c):
   #{(s_0,...,s_r) in S_b : s_j of type lambda_j, s_0 s_1 ... s_r = c}
       = b^r * prod_j (l_j - 1)! / prod_s m_{j,s}!
Only the finite fibres are factors; the full cycle c is the infinity fibre.

Usage: python rev_gj_tuples.py   (runs a fixed list of small cases)
Pure Python, no sympy, no Lean.
"""
from itertools import permutations
from math import factorial
from collections import Counter, defaultdict


def cycle_type(p):
    n = len(p)
    seen = [False] * n
    ct = []
    for i in range(n):
        if not seen[i]:
            L = 0
            j = i
            while not seen[j]:
                seen[j] = True
                j = p[j]
                L += 1
            ct.append(L)
    return tuple(sorted(ct, reverse=True))


def compose(p, q):
    # (p*q)(i) = p(q(i))
    return tuple(p[q[i]] for i in range(len(p)))


def inverse(p):
    inv = [0] * len(p)
    for i, x in enumerate(p):
        inv[x] = i
    return tuple(inv)


def full_cycle(b):
    return tuple((i + 1) % b for i in range(b))


def class_elements(b, lam):
    return [p for p in permutations(range(b)) if cycle_type(p) == tuple(sorted(lam, reverse=True))]


def count_tuples(b, types):
    c = full_cycle(b)
    # distribution of partial products over all perms of the chosen classes
    dist = {tuple(range(b)): 1}
    for lam in types:
        cls = class_elements(b, lam)
        new = defaultdict(int)
        for g, cnt in dist.items():
            for s in cls:
                new[compose(g, s)] += cnt
        dist = new
    return dist.get(c, 0)


def gj_formula(b, types):
    r_plus_1 = len(types)
    val = factorial(0) * 1
    val = b ** (r_plus_1 - 1)
    for lam in types:
        l = len(lam)
        mult = Counter(lam)
        den = 1
        for s, m in mult.items():
            den *= factorial(m)
        val = val * factorial(l - 1) / den
    return val


def defect_ok(b, types):
    return sum(b - len(lam) for lam in types) == b - 1


cases = [
    # (b, [types of the finite fibres])  -- all satisfy the minimal defect condition
    (3, [(2, 1), (1, 1, 1)]),                 # r = 1 style, sanity
    (3, [(1, 2), (2, 1), (1, 1, 1)]),         # r = 2, profile (1,0), zero fibre (1,2)
    (3, [(1, 2), (1, 1, 1), (2, 1)]),         # same, other order of factors
    (4, [(2, 2), (2, 1, 1)]),                 # r = 1, k = 2, m = 2, b = 4
    (4, [(1, 1, 2), (2, 2), (1, 1, 1, 1)]),   # three finite fibres, b = 4
    (5, [(3, 2), (2, 2, 1)]),                 # r = 1, k = 3, m = 1, b = 5
    (6, [(2, 2, 2), (2, 2, 1, 1)]),           # r = 1, k = 2, m = 3, b = 6
    (4, [(2, 1, 1), (2, 1, 1), (2, 2)]),      # r = 2 style, b = 4, defect 2+2+... check
]

if __name__ == "__main__":
    for b, types in cases:
        ok = defect_ok(b, types)
        got = count_tuples(b, types) if ok else None
        want = gj_formula(b, types) if ok else None
        status = "MATCH" if ok and abs(got - want) < 1e-9 else ("MISMATCH" if ok else "skip (defect != b-1)")
        print(f"b={b} types={types} defect_ok={ok} brute={got} formula={want} -> {status}")
