"""Compare exact dimensions from the division system with the profile formula.
Requires SymPy. Run without arguments for small examples.
"""
from itertools import product
from math import comb, factorial, prod
from sympy import Poly, QQ, S, div, expand, groebner, symbols


def profiles(k, n, j, r):
    """Return dictionary keyed by the trace invariants tested below."""
    m, h, e = (n, 2, 0) if j == 1 else (n//2, 4, n%2)
    assert k % r == h % r == (2*e) % r == 0 and r in (2, 4)
    d, b = m+e, (k+2*n)//r
    ans = {}
    for u in product(range(min(d, b//2)+1), repeat=r):
        if sum(u) != d or (not e and b == 2*u[0]):
            continue
        if e:
            if u[0] < u[1]:
                continue
            key = ((u[0]-u[1])**2,)
        elif r == 2:
            key = (u[0]-u[1],)
        else:
            if u[2] < u[3]:
                continue
            key = (u[0]+u[1]-u[2]-u[3], u[0]-u[1], (u[2]-u[3])**2)
        num = b**(r-1)*factorial(d)*prod(factorial(b-w-1) for w in u)
        den = factorial(m)*prod(factorial(w)*factorial(b-2*w) for w in u)
        if e:
            den *= 1+(u[0] == u[1])
        else:
            num *= b-2*u[0]
            if r == 4 and u[2] != u[3]:
                num *= 2
        assert not num % den and key not in ans
        ans[key] = num//den
    assert sum(ans.values()) == comb(k+2*n-d-1, m)
    return ans


def equations(k, n, j, r):
    """Build the division system independently and sum powers at roots of D."""
    t = symbols('t')
    m, h, e = (n, 2, 0) if j == 1 else (n//2, 4, n%2)
    c = symbols('c1:'+str(m+1))
    Q = t**m+sum(z*t**(m-i-1) for i, z in enumerate(c))
    F = Poly(t**k*(t-1)**(2*e)*Q**h, t)
    D = Poly(((k+2)*t-k)*Q+h*t*(t-1)*Q.diff(t) if e else k*Q+h*t*Q.diff(t), t)
    H, R = div(F, D**2)
    U, rem = div(R.diff(t), D)
    assert rem.is_zero
    eq = [z for z in U.all_coeffs() if z != 0]+([] if e else [H.eval(1)])
    A = Poly(t**(k//r)*(t-1)**(2*e//r)*Q**(h//r), t)

    def trace(p):
        # The coefficient of 1/t at infinity in p D'/D.
        return div(p*D.diff(t), D)[1].nth(D.degree()-1)/D.LC()

    if e:
        invariants = [(trace(A)**2, R.nth(0))]
    elif r == 2:
        invariants = [(trace(A), A.eval(1))]
    else:
        a = A.eval(1)
        invariants = [(trace(A**2), a**2),
                      (trace(A)*a**2+trace(A**3), 2*a**3),
                      (-(trace(A)*a**2-trace(A**3))**2, 4*a**6)]
    return c, eq, invariants


def dimension(c, eq):
    G = groebner(eq, *c, order='grevlex', domain=QQ)
    if G.contains(S.One):
        return 0
    leading = [g.LM(order=G.order).exponents for g in G.polys]
    bounds = [min(r[i] for r in leading if sum(r) == r[i]) for i in range(len(c))]
    return sum(not any(all(a >= b for a, b in zip(mon, lm)) for lm in leading)
               for mon in product(*map(range, bounds)))


def check(k, n, j, r):
    c, eq, invariants = equations(k, n, j, r)
    ans = profiles(k, n, j, r)
    assert dimension(c, eq) == sum(ans.values())
    found = {key: dimension(c, eq+[expand(num-z*den)
                                  for (num, den), z in zip(invariants, key)])
             for key in ans}
    print((k, n, j, r), found, flush=True)
    assert found == ans


if __name__ == '__main__':
    for j, ns in [(1, (1, 2)), (2, (2, 3, 4, 5))]:
        for n in ns:
            for k in ((2, 4, 6, 8) if n <= 3 else (2, 4)):
                check(k, n, j, 2)
    for k, n in ((4, 2), (8, 2), (12, 2), (4, 4)):
        check(k, n, 2, 4)
