"""Reviewer's check of note 08: W(z) = k(z^N-1) - N(z^m - z^2), N=k+4, m=k+2, odd k.
Checks: multiplicity of root 1 is 3, W(-1)=8, P = W/(z-1)^3 has degree k+1, and
factor degrees of P over Q for odd k in a range (note: 'P irreducible for 3<=k<=301')."""
import sympy as sp
z = sp.symbols("z")
def P_of(k):
    N, m = k + 4, k + 2
    W = sp.expand(k * (z**N - 1) - N * (z**m - z**2))
    q, r = sp.div(sp.Poly(W, z), sp.Poly((z - 1) ** 3, z))
    return W, q, r
for k in range(3, 42, 2):
    W, q, r = P_of(k)
    mult = sp.Poly(W, z).as_expr()
    mult1 = 0
    tmp = sp.Poly(W, z)
    while tmp.eval(1) == 0:
        mult1 += 1
        tmp = sp.Poly(sp.quo(tmp.as_expr(), z - 1), z)
    fl = sp.factor_list(q.as_expr(), z)[1]
    degs = sorted(sp.degree(f, z) for f, e in fl for _ in range(e))
    print(f"k={k}: mult(1)={mult1} W(-1)={W.subs(z,-1)} rem_ok={r.is_zero} deg P={q.degree()} P factor degrees={degs}")
