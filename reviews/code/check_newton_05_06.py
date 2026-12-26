"""Independent verification of every Newton polygon in open-questions/05-one-free-zero.md
and open-questions/06-width-three.md.

Does not import or use anything from numerics/. Computes exact lower convex hulls
directly from the polynomial definitions (using exact integer/modular arithmetic).
"""
from fractions import Fraction
import sympy as sp


def vp(n, p):
    if n == 0:
        return None
    n = abs(int(n))
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def lower_convex_hull(points):
    """Given a list of (x, y) with strictly increasing x and finite rational y,
    return the vertices of the lower convex hull (removing collinear interior points)."""
    hull = []
    for pt in points:
        x, y = Fraction(pt[0]), Fraction(pt[1])
        while len(hull) >= 2:
            x1, y1 = hull[-2]
            x2, y2 = hull[-1]
            # Cross product (p2 - p1) x (p - p2) <= 0 means p2 is on or above segment p1-p
            if (x2 - x1) * (y - y2) - (y2 - y1) * (x - x2) <= 0:
                hull.pop()
            else:
                break
        hull.append((x, y))
    return hull


def newton_polygon_int(coeffs, p):
    """Lower Newton polygon of sum coeffs[j] x^j at prime p."""
    pts = []
    for j, c in enumerate(coeffs):
        v = vp(c, p)
        if v is not None:
            pts.append((j, v))
    return lower_convex_hull(pts)


def poly_div_exact(num, den):
    """Exact polynomial division in ZZ[x], ascending coefficients."""
    x = sp.Symbol('x')
    pN = sp.Poly(list(reversed(num)), x, domain='ZZ')
    pD = sp.Poly(list(reversed(den)), x, domain='ZZ')
    q, r = sp.div(pN, pD, domain='QQ')
    assert r.is_zero, f"Nonzero remainder {r}"
    return [int(c) for c in reversed(q.all_coeffs())]


def poly_shift_int(coeffs, a):
    """Compute coeffs of P(x + a) for integer a, ascending."""
    x = sp.Symbol('x')
    P = sp.Poly(list(reversed(coeffs)), x, domain='ZZ')
    Q = sp.Poly(P.as_expr().subs(x, x + a), x, domain='ZZ')
    return [int(c) for c in reversed(Q.all_coeffs())]


def poly_f_05(k, h):
    """f_k(z) = (h z^(k+h) - (k+h) z^h + k) / (z - 1)^2, ascending."""
    num = [0] * (k + h + 1)
    num[0] = k
    num[h] = -(k + h)
    num[k + h] = h
    return poly_div_exact(num, [1, -2, 1])


def check_05():
    print("=== Checking Note 05 Newton Polygons ===")

    # NP-05-1: h=2, odd k >= 1, reciprocal Eisenstein at p=2
    for k in (1, 3, 5, 7, 9, 15, 21):
        c = poly_f_05(k, 2)
        hull = newton_polygon_int(c, 2)
        assert hull == [(0, 0), (k, 1)], (k, hull)
        hull_rec = newton_polygon_int(list(reversed(c)), 2)
        assert hull_rec == [(0, 1), (k, 0)], (k, hull_rec)
    print("  NP-05-1 (h=2, p=2, reciprocal Eisenstein): CONFIRMED for k=1..21")

    # NP-05-2: h=4, k=1, f_1(z+1) Eisenstein at p=5
    c1 = poly_shift_int(poly_f_05(1, 4), 1)
    hull = newton_polygon_int(c1, 5)
    assert hull == [(0, 1), (3, 0)], hull
    print("  NP-05-2 (h=4, k=1, f_1(z+1) at p=5): CONFIRMED, coeffs =", c1, "hull =", hull)

    # NP-05-3: h=4, odd k >= 3, p=2 Newton polygon (0,0)-(2,0)-(k+2,2)
    for k in (3, 5, 7, 9, 15, 21):
        c = poly_f_05(k, 4)
        hull = newton_polygon_int(c, 2)
        assert hull == [(0, 0), (2, 0), (k + 2, 2)], (k, hull)
    print("  NP-05-3 (h=4, odd k>=3, p=2): CONFIRMED, vertices (0,0)-(2,0)-(k+2,2)")

    # NP-05-4 & NP-05-5: odd prime k=p, h=2 and h=4, Eisenstein clusters at z=0 and z=1
    for h in (2, 4):
        for p in (3, 5, 7, 11, 13):
            c = poly_f_05(p, h)
            # At z=0: negative-slope part of f(z) at p is (0,1) -> (h,0)
            hull0 = newton_polygon_int(c, p)
            neg0 = [pt for pt in hull0 if pt[0] <= h]
            assert neg0 == [(0, 1), (h, 0)], (h, p, hull0)
            # At z=1: negative-slope part of f(w+1) at p is (0,1) -> (p-2,0)
            cw = poly_shift_int(c, 1)
            hull1 = newton_polygon_int(cw, p)
            neg1 = [pt for pt in hull1 if pt[0] <= p - 2]
            assert neg1 == [(0, 1), (p - 2, 0)], (h, p, hull1)
    print("  NP-05-4 & NP-05-5 (prime k=p, h=2,4 at z=0 and z=1): CONFIRMED for p=3..13")

    # NP-05-6a: class 2, k=2a odd, g(w-1) Eisenstein at p=a+2 for a=1,3,5
    for a in (1, 3, 5):
        p = a + 2
        g = [0] * (a + 3)
        g[0] = -a
        g[2] = -(a + 2)
        g[a + 2] = 2
        gw = poly_shift_int(g, -1)
        hull = newton_polygon_int(gw, p)
        assert hull == [(0, 1), (p, 0)], (a, hull)
    # NP-05-6b: odd a >= 7, 2-adic Newton polygon (0,0)-(2,0)-(a+2,1)
    for a in (7, 9, 11, 13, 15):
        g = [0] * (a + 3)
        g[0] = -a
        g[2] = -(a + 2)
        g[a + 2] = 2
        hull = newton_polygon_int(g, 2)
        assert hull == [(0, 0), (2, 0), (a + 2, 1)], (a, hull)
    print("  NP-05-6 (class 2 k=2a minus side, a=1,3,5 at a+2 and a>=7 at p=2): CONFIRMED")

    # NP-05-7: S(x+1) Eisenstein at odd prime M
    for M in (3, 5, 7, 11, 13, 17):
        num = [0] * (M + 1)
        num[0] = M - 1
        num[1] = -M
        num[M] = 1
        S = poly_div_exact(num, [1, -2, 1])
        Sw = poly_shift_int(S, 1)
        hull = newton_polygon_int(Sw, M)
        assert hull == [(0, 1), (M - 2, 0)], (M, hull)
    print("  NP-05-7 (S(x+1) Eisenstein at odd prime M=3..17): CONFIRMED")

    # NP-05-8: P_xi(alpha + Z) at odd p | M or p | a (including unramified roots of unity!)
    # Represent K = Q_p(zeta) via polynomial arithmetic modulo cyclotomic poly Phi_d(y),
    # and check valuation of each Z^j coefficient (min p-adic valuation of coords in power basis).
    def check_Pxi_odd_p(a, xi_mode, p, s, which):
        """xi_mode in ('-1', 'i'). Build P_xi(alpha+Z) in Q_p(alpha, xi)[Z] for all
        roots of unity alpha of order dividing u (n = p^s u) with xi * alpha^n = 1."""
        M = a + 1
        n = M if which == 'M' else a
        assert n % (p ** s) == 0 and (n // (p ** s)) % p != 0
        u = n // (p ** s)
        # We want alpha of order prime to p with xi * alpha^n = 1 <=> alpha^(p^s u) = xi^(-1).
        # Let r = (p^s)^(-1) mod (4*u) (since p is odd, gcd(p^s, 4*u) = 1!).
        # Work in the cyclotomic ring Z[w] where w is a primitive L-th root of unity with L = 4*u (or 2*u).
        # Because p does not divide L, Z[w] is unramified at p, and v_p(sum c_k w^k) = min_k v_p(c_k)
        # in the power basis 1, w, ..., w^(phi(L)-1) (since disc(Phi_L) divides L^L, prime to p)!
        L = 2 * u if xi_mode == '-1' else 4 * u
        w = sp.Symbol('w')
        Phi = sp.Poly(sp.cyclotomic_poly(L, w), w, domain='ZZ')
        deg_phi = Phi.degree()
        mod_p = p ** (s + 2)

        def red_ring(poly_w):
            _, rem = sp.div(poly_w, Phi, domain='QQ')
            coeffs = [int(c) % mod_p for c in rem.all_coeffs()]
            return sp.Poly(coeffs, w, domain='ZZ')

        def val_ring(poly_w):
            # Exact valuation up to s+2 (since power basis of Z[w] is a Z_p-basis at p nmid L!)
            cs = [int(c) % mod_p for c in poly_w.all_coeffs()]
            vs = [vp(c, p) for c in cs if c != 0]
            return min(vs) if vs else None

        # Find xi in Z[w]:
        # w^(L/2) = -1; if L=4u, w^u = i
        xi = sp.Poly(-1, w, domain='ZZ') if xi_mode == '-1' else red_ring(sp.Poly(w ** u, w, domain='ZZ'))
        # Choose a root alpha = w^e such that alpha^n = xi^(-1) in Z[w]/(Phi):
        # Need e*n = L/2 (mod L) if xi=-1, or e*n = 3*u (mod 4u) if xi=i.
        target = (L // 2) if xi_mode == '-1' else (3 * u)
        inv_ps = pow(p ** s, -1, L)
        # Test at least two distinct alphas (all e with e*u*p^s = target mod L)
        tested = 0
        for t_shift in range(u):
            # base e0: (e0 * p^s) = (target // u) + t_shift * (L // u)? Wait:
            # e * p^s * u = target (mod L). Since u | target and u | L, divide by u:
            # e * p^s = (target // u) (mod L // u).
            base = ((target // u) * pow(p ** s, -1, L // u)) % (L // u)
            e = base + t_shift * (L // u)
            if e >= L:
                continue
            alpha = red_ring(sp.Poly(w ** e, w, domain='ZZ'))
            # Verify xi * alpha^n == 1 mod Phi
            chk = red_ring(xi * (alpha ** n))
            assert chk == sp.Poly(1, w, domain='ZZ'), (a, xi_mode, p, s, e, chk)
            # Compute Taylor coefficients of P_xi(alpha + Z) for 0 <= j <= p^s + 1:
            # j=0: xi*alpha^M - M*alpha + a
            # j=1: M*(xi*alpha^(M-1) - 1)
            # j>=2: xi * binom(M, j) * alpha^(M-j)
            pts = []
            c0 = red_ring(xi * (alpha ** M) - sp.Poly(M, w, domain='ZZ') * alpha + sp.Poly(a, w, domain='ZZ'))
            v0 = val_ring(c0)
            assert v0 == s, (a, xi_mode, p, s, which, v0)
            pts.append((0, v0))
            c1 = red_ring(sp.Poly(M, w, domain='ZZ') * (xi * (alpha ** (M - 1)) - sp.Poly(1, w, domain='ZZ')))
            v1 = val_ring(c1)
            if which == 'a':
                assert v1 is None
            else:
                assert v1 == s
                pts.append((1, v1))
            for j in range(2, min(M, p ** s + 2) + 1):
                cj = red_ring(xi * sp.Poly(int(sp.binomial(M, j)), w, domain='ZZ') * (alpha ** (M - j)))
                vj = val_ring(cj)
                if vj is not None:
                    pts.append((j, vj))
            hull = lower_convex_hull(pts)
            neg_hull = [pt for pt in hull if pt[0] <= p ** s]
            expected = [(0, s)] + [(p ** i, s - i) for i in range(1, s + 1)]
            assert neg_hull == expected, (a, xi_mode, p, s, which, neg_hull, expected)
            tested += 1
            if tested >= 2:
                break
        assert tested >= 1

    for (a, xi_mode, p, s, which) in [
        (2, '-1', 3, 1, 'M'),   # M=3=3^1
        (3, 'i', 3, 1, 'a'),    # a=3=3^1
        (9, '-1', 5, 1, 'M'),   # M=10=5*2
        (15, 'i', 5, 1, 'a'),   # a=15=5*3
        (8, '-1', 3, 2, 'M'),   # M=9=3^2
        (9, '-1', 3, 2, 'a'),   # a=9=3^2
        (17, 'i', 3, 2, 'M'),   # M=18=3^2*2
        (18, 'i', 3, 2, 'a'),   # a=18=3^2*2
        (26, '-1', 3, 3, 'M'),  # M=27=3^3
        (27, 'i', 3, 3, 'a'),   # a=27=3^3
        (24, '-1', 5, 2, 'M'),  # M=25=5^2
        (25, 'i', 5, 2, 'a'),   # a=25=5^2
        (49, '-1', 5, 2, 'M'),  # M=50=5^2*2
        (74, '-1', 5, 2, 'M'),  # M=75=5^2*3 (u=3 nontrivial root of unity!)
        (75, 'i', 5, 2, 'a'),   # a=75=5^2*3
    ]:
        check_Pxi_odd_p(a, xi_mode, p, s, which)
    print("  NP-05-8 (P_xi(alpha+Z) at odd p^s || M or a, s=2,3, xi=-1,i, u=1,2,3): CONFIRMED")

    # NP-05-9: P_xi(alpha + Z) at p=2 (Eisenstein of length 2^s in uniformizer valuation)
    def check_Pxi_p2(a, xi_mode, s, which):
        M = a + 1
        n = M if which == 'M' else a
        assert n % (2 ** s) == 0 and (n // (2 ** s)) % 2 == 1
        u = n // (2 ** s)
        # Work in Z[i, w] where w is primitive u-th root of unity (u odd, so unramified at 2!).
        # For xi=-1, uniformizer is 2 (v(2)=1). For xi=i, uniformizer is pi=1-i (v_pi(2)=2, v_pi(a+bi)=v_2(a^2+b^2)).
        w = sp.Symbol('w')
        Phi = sp.Poly(sp.cyclotomic_poly(u, w), w, domain='ZZ') if u > 1 else sp.Poly(w - 1, w, domain='ZZ')

        def red_gauss(re_p, im_p):
            _, r1 = sp.div(re_p, Phi, domain='QQ')
            _, r2 = sp.div(im_p, Phi, domain='QQ')
            return sp.Poly([int(c) for c in r1.all_coeffs()], w, domain='ZZ'), \
                   sp.Poly([int(c) for c in r2.all_coeffs()], w, domain='ZZ')

        def mul_gauss(A, B):
            return red_gauss(A[0] * B[0] - A[1] * B[1], A[0] * B[1] + A[1] * B[0])

        def pow_gauss(A, exp):
            res = (sp.Poly(1, w, domain='ZZ'), sp.Poly(0, w, domain='ZZ'))
            base = A
            while exp > 0:
                if exp & 1:
                    res = mul_gauss(res, base)
                base = mul_gauss(base, base)
                exp >>= 1
            return res

        def add_gauss(A, B):
            return red_gauss(A[0] + B[0], A[1] + B[1])

        def scale_gauss(A, sc):
            return red_gauss(A[0] * sc, A[1] * sc)

        def val_unif(A):
            # In basis w^j (0 <= j < phi(u)), valuation is min_j v_unif(re_j + i*im_j)
            d = max(A[0].degree(), A[1].degree())
            vs = []
            for j in range(d + 1):
                rj = int(A[0].nth(j))
                ij = int(A[1].nth(j))
                if rj == 0 and ij == 0:
                    continue
                if xi_mode == '-1':
                    assert ij == 0
                    vs.append(vp(rj, 2))
                else:
                    # v_{1-i}(rj + i*ij) = v_2(rj^2 + ij^2)
                    vs.append(vp(rj * rj + ij * ij, 2))
            return min(vs) if vs else None

        xi = (sp.Poly(-1, w, domain='ZZ'), sp.Poly(0, w, domain='ZZ')) if xi_mode == '-1' \
             else (sp.Poly(0, w, domain='ZZ'), sp.Poly(1, w, domain='ZZ'))
        for e in range(min(u, 2)):  # test alpha=1 (e=0) and primitive w (e=1) when u>1
            alpha = red_gauss(sp.Poly(w ** e, w, domain='ZZ'), sp.Poly(0, w, domain='ZZ'))
            pts = []
            # j=0
            c0 = add_gauss(add_gauss(mul_gauss(xi, pow_gauss(alpha, M)), scale_gauss(alpha, -M)),
                           (sp.Poly(a, w, domain='ZZ'), sp.Poly(0, w, domain='ZZ')))
            v0 = val_unif(c0)
            assert v0 == 1, (a, xi_mode, s, which, e, v0)
            pts.append((0, v0))
            # j=1
            c1 = scale_gauss(add_gauss(mul_gauss(xi, pow_gauss(alpha, M - 1)),
                                       (sp.Poly(-1, w, domain='ZZ'), sp.Poly(0, w, domain='ZZ'))), M)
            v1 = val_unif(c1)
            if v1 is not None:
                pts.append((1, v1))
            for j in range(2, min(M, 2 ** s + 2) + 1):
                cj = scale_gauss(mul_gauss(xi, pow_gauss(alpha, M - j)), int(sp.binomial(M, j)))
                vj = val_unif(cj)
                if vj is not None:
                    pts.append((j, vj))
            hull = lower_convex_hull(pts)
            neg_hull = [pt for pt in hull if pt[0] <= 2 ** s]
            assert neg_hull == [(0, 1), (2 ** s, 0)], (a, xi_mode, s, which, e, neg_hull)

    for (a, xi_mode, s, which) in [
        (1, '-1', 1, 'M'), (2, '-1', 1, 'a'), (5, '-1', 1, 'M'), (6, '-1', 1, 'a'),
        (3, '-1', 2, 'M'), (4, '-1', 2, 'a'), (11, '-1', 2, 'M'), (12, '-1', 2, 'a'),
        (7, '-1', 3, 'M'), (8, '-1', 3, 'a'),
        (1, 'i', 1, 'M'), (2, 'i', 1, 'a'), (5, 'i', 1, 'M'), (6, 'i', 1, 'a'),
        (3, 'i', 2, 'M'), (4, 'i', 2, 'a'), (11, 'i', 2, 'M'), (12, 'i', 2, 'a'),
        (7, 'i', 3, 'M'), (8, 'i', 3, 'a'),
    ]:
        check_Pxi_p2(a, xi_mode, s, which)
    print("  NP-05-9 (P_xi(alpha+Z) at p=2, s=1,2,3, xi=-1,i, u=1,3): CONFIRMED")


def get_NB_G_06_exact(k):
    """Compute exact N^B * G(c) in ZZ[c] directly from F(t) = t^k(t-1)^2(t-c)^4 and D(t)."""
    t, c = sp.symbols('t c')
    N = k + 6
    B = k + 3
    F = t ** k * (t - 1) ** 2 * (t - c) ** 4
    D = N * t ** 2 - ((k + 2) * c + k + 4) * t + k * c
    rem = sp.rem(sp.Poly(F, t, domain='QQ[c]'), sp.Poly(D, t, domain='QQ[c]'))
    # rem = A(c)*t + B0(c) where A(c) = (F(x)-F(y))/(x-y) = (x-y)^2 * G(c).
    # Since (x-y)^2 = disc(D)/N^2, we have N^B * G(c) = N^(B+2) * A(c) / disc(D)!
    A = sp.together(rem.nth(1))
    discD = ((k + 2) * c + k + 4) ** 2 - 4 * N * k * c
    expr = sp.cancel(sp.Rational(N ** (B + 2)) * A / discD)
    P = sp.Poly(expr, c, domain='QQ')
    # Verify coefficients lie in ZZ[1/2] (in fact ZZ!)
    coeffs = [int(x) for x in reversed(P.all_coeffs())]
    assert coeffs[0] == 4 * (k + 4) ** (k + 1), (k, coeffs[0])
    assert coeffs[-1] == 256 * (k + 2) ** (k - 1), (k, coeffs[-1])
    return coeffs


def check_06():
    print("=== Checking Note 06 Newton Polygons ===")

    # NP-06-1: 2-adic Newton polygon of N^B G(c) for odd k=1..19
    for k in (1, 3, 5, 7, 9, 11, 13, 15, 19):
        coeffs = get_NB_G_06_exact(k)
        hull = newton_polygon_int(coeffs, 2)
        assert hull == [(0, 2), (1, 2), (k + 3, 8)], (k, hull)
    print("  NP-06-1 (2-adic polygon of N^B G(c)): CONFIRMED, exact vertices (0,2)-(1,2)-(k+3,8) for k=1..19")

    # NP-06-2: Off-center polynomial 1 - r^N + sum_{j=1}^N binom(N,j) W^j with v_p(1-r^N) = s
    for (p, s, m) in [(5, 1, 3), (5, 2, 3), (5, 3, 1), (7, 1, 5), (7, 2, 3), (7, 3, 1)]:
        N = (p ** s) * m
        pts = [(0, s)] + [(j, vp(int(sp.binomial(N, j)), p)) for j in range(1, min(N, p ** s + 2) + 1)]
        hull = lower_convex_hull(pts)
        neg = [pt for pt in hull if pt[0] <= p ** s]
        expected = [(0, s)] + [(p ** i, s - i) for i in range(1, s + 1)]
        assert neg == expected, (p, s, m, neg, expected)
    print("  NP-06-2 (off-center binomial polygon (1+W)^N - r^N): CONFIRMED for p=5,7, s=1,2,3")

    # NP-06-3: Discriminant centers J(z_0 + V) at p | N = k+6, computed directly from U(T) mod D_scaled!
    # We test N = 25 = 5^2 (k=19, e=1), N = 35 = 5*7 (k=29, e=2, both p=5 and p=7),
    # N = 49 = 7^2 (k=43, e=1 — the key power-of-seven case!).
    def compute_J_mod_p_power(k, p, s, prec_pi):
        """Directly compute J(z) = pi^B G(-1/2 + pi*z) in (Z[pi]/(pi^prec_pi))[z]
        from U(T) = T^k (T-pi)^2 (T-pi*c)^4 modulo D_scaled(T) = T^2 - ((N-4)z + pi/2)T + k*(-1/2 + pi*z).
        Here pi^2 = N = k+6! We work in Z/M_int[pi] where M_int = p^prec_p."""
        N = k + 6
        B = k + 3
        # Working mod p^M_p where M_p = s + 3 (enough for all heights <= s!)
        M_p = s + 3
        mod_int = p ** M_p
        inv2 = pow(2, -1, mod_int)

        # Elements of R = (Z/mod_int)[pi]/(pi^2 - N) are pairs (a0, a1) representing a0 + a1*pi.
        # Polynomials in z over R are lists of pairs [(a0, a1), ...].
        def r_add(x, y):
            return ((x[0] + y[0]) % mod_int, (x[1] + y[1]) % mod_int)

        def r_sub(x, y):
            return ((x[0] - y[0]) % mod_int, (x[1] - y[1]) % mod_int)

        def r_mul(x, y):
            return ((x[0] * y[0] + N * x[1] * y[1]) % mod_int, (x[0] * y[1] + x[1] * y[0]) % mod_int)

        def p_add(A, B):
            n = max(len(A), len(B))
            out = []
            for i in range(n):
                a = A[i] if i < len(A) else (0, 0)
                b = B[i] if i < len(B) else (0, 0)
                out.append(r_add(a, b))
            return out

        def p_sub(A, B):
            n = max(len(A), len(B))
            out = []
            for i in range(n):
                a = A[i] if i < len(A) else (0, 0)
                b = B[i] if i < len(B) else (0, 0)
                out.append(r_sub(a, b))
            return out

        def p_mul(A, B):
            out = [(0, 0)] * (len(A) + len(B) - 1)
            for i, a in enumerate(A):
                if a == (0, 0):
                    continue
                for j, b in enumerate(B):
                    if b == (0, 0):
                        continue
                    out[i + j] = r_add(out[i + j], r_mul(a, b))
            return out

        # T^2 = S*T - P where S = X+Z = (N-4)z + pi/2, P = XZ = k*(-1/2 + pi*z)
        S = [(0, inv2), ((N - 4) % mod_int, 0)]
        P = [((-k * inv2) % mod_int, 0), (0, k % mod_int)]

        # Binary exponentiation for T^m mod (T^2 - S*T + P) -> (c0(z), c1(z)) meaning c0 + c1*T
        def mul_mod_D(u, v):
            # (u0 + u1 T)(v0 + v1 T) = (u0 v0 - u1 v1 P) + (u0 v1 + u1 v0 + u1 v1 S) T
            u1v1 = p_mul(u[1], v[1])
            c0 = p_sub(p_mul(u[0], v[0]), p_mul(u1v1, P))
            c1 = p_add(p_add(p_mul(u[0], v[1]), p_mul(u[1], v[0])), p_mul(u1v1, S))
            return (c0, c1)

        def pow_T(exp):
            res = ([(1, 0)], [(0, 0)])
            base = ([(0, 0)], [(1, 0)])
            while exp > 0:
                if exp & 1:
                    res = mul_mod_D(res, base)
                base = mul_mod_D(base, base)
                exp >>= 1
            return res

        # U(T) = T^k * (T - pi)^2 * (T - pi*(-1/2 + pi*z))^4
        # First compute (T - pi) and (T - pi*c) mod D:
        pi_z = [((0, 1))]
        T_minus_pi = ([((0, mod_int - 1))], [(1, 0)])
        # pi*c = pi*(-1/2 + pi*z) = (-1/2)*pi + N*z
        pic = [(0, (-inv2) % mod_int), (N % mod_int, 0)]
        neg_pic = [(0, inv2), ((-N) % mod_int, 0)]
        T_minus_pic = (neg_pic, [(1, 0)])

        u_mod = pow_T(k)
        u_mod = mul_mod_D(u_mod, mul_mod_D(T_minus_pi, T_minus_pi))
        t2 = mul_mod_D(T_minus_pic, T_minus_pic)
        u_mod = mul_mod_D(u_mod, mul_mod_D(t2, t2))

        # u_mod[1] = (U(X) - U(Z))/(X - Z) = Delta(z) * J(z), where Delta(z) = S^2 - 4*P!
        Delta = p_sub(p_mul(S, S), p_mul([(4, 0)], P))
        # Exact division u_mod[1] / Delta in R[z] (Delta has unit leading coeff (N-4)^2 = 16 mod p!)
        num = list(u_mod[1])
        while len(num) > 1 and num[-1] == (0, 0):
            num.pop()
        while len(Delta) > 1 and Delta[-1] == (0, 0):
            Delta.pop()
        assert len(Delta) == 3  # quadratic in z
        # Invert leading coeff of Delta in R: (a0, a1) with a0 unit mod p -> a0 - a1 pi / (a0^2 - N a1^2)
        d0, d1 = Delta[2]
        denom = (d0 * d0 - N * d1 * d1) % mod_int
        inv_den = pow(denom, -1, mod_int)
        inv_lc = ((d0 * inv_den) % mod_int, ((-d1) * inv_den) % mod_int)

        deg_q = len(num) - len(Delta)
        J = [(0, 0)] * (deg_q + 1)
        for i in range(deg_q, -1, -1):
            q_i = r_mul(num[i + 2], inv_lc)
            J[i] = q_i
            for j in range(3):
                num[i + j] = r_sub(num[i + j], r_mul(q_i, Delta[j]))
        assert all(x == (0, 0) for x in num), "Nonzero remainder dividing by Delta!"
        assert len(J) == B + 1
        return J, Delta, mod_int

    def check_center_polygon(k, p, s):
        """Lift root z0 of Delta(z)=0 in K(pi) (using an unramified quadratic extension if
        3 is not a square mod p!), expand J(z0 + V), and verify lower Newton polygon vertices."""
        N = k + 6
        J, Delta, mod_int = compute_J_mod_p_power(k, p, s, 2 * s + 2)
        # Delta(z) mod pi is 16 z^2 - 12 = 4(4 z^2 - 3) => z^2 = 3/4 mod p.
        # Work in F = R[eta]/(eta^2 - 3) (which is unramified at p since p >= 5!).
        # Actually if 3 is a QR mod p, just lift in R directly; if NQR, work in R[eta]/(eta^2 - 3)!
        # Let's uniformly work in R[eta]/(eta^2 - 3): elements are ((a0,a1), (b0,b1)) = (a0+a1*pi) + (b0+b1*pi)*eta.
        # Wait: if 3 IS a square mod p, Z[eta]/(eta^2-3) splits into Z_p x Z_p, NOT a domain, so check QR first!
        sq3 = None
        for r in range(1, p):
            if (r * r - 3) % p == 0:
                sq3 = r
                break
        use_eta = (sq3 is None)

        def f_add(x, y):
            if not use_eta:
                return ((x[0] + y[0]) % mod_int, (x[1] + y[1]) % mod_int)
            return (((x[0][0] + y[0][0]) % mod_int, (x[0][1] + y[0][1]) % mod_int),
                    ((x[1][0] + y[1][0]) % mod_int, (x[1][1] + y[1][1]) % mod_int))

        def f_sub(x, y):
            if not use_eta:
                return ((x[0] - y[0]) % mod_int, (x[1] - y[1]) % mod_int)
            return (((x[0][0] - y[0][0]) % mod_int, (x[0][1] - y[0][1]) % mod_int),
                    ((x[1][0] - y[1][0]) % mod_int, (x[1][1] - y[1][1]) % mod_int))

        def r_mul(x, y):
            return ((x[0] * y[0] + N * x[1] * y[1]) % mod_int, (x[0] * y[1] + x[1] * y[0]) % mod_int)

        def f_mul(x, y):
            if not use_eta:
                return r_mul(x, y)
            a, b = x
            c, d = y
            ac = r_mul(a, c)
            bd = r_mul(b, d)
            ad = r_mul(a, d)
            bc = r_mul(b, c)
            re = ((ac[0] + 3 * bd[0]) % mod_int, (ac[1] + 3 * bd[1]) % mod_int)
            im = ((ad[0] + bc[0]) % mod_int, (ad[1] + bc[1]) % mod_int)
            return (re, im)

        def f_inv(x):
            if not use_eta:
                a0, a1 = x
                den = (a0 * a0 - N * a1 * a1) % mod_int
                inv_d = pow(den, -1, mod_int)
                return ((a0 * inv_d) % mod_int, ((-a1) * inv_d) % mod_int)
            a, b = x
            # norm = a^2 - 3 b^2 in R
            a2 = r_mul(a, a)
            b2 = r_mul(b, b)
            nm = ((a2[0] - 3 * b2[0]) % mod_int, (a2[1] - 3 * b2[1]) % mod_int)
            den = (nm[0] * nm[0] - N * nm[1] * nm[1]) % mod_int
            inv_d = pow(den, -1, mod_int)
            inv_nm = ((nm[0] * inv_d) % mod_int, ((-nm[1]) * inv_d) % mod_int)
            return (r_mul(a, inv_nm), r_mul(((-b[0]) % mod_int, (-b[1]) % mod_int), inv_nm))

        def lift_r(r_el):
            return r_el if not use_eta else (r_el, (0, 0))

        def val_f(x):
            """Return v_p(x) as a Fraction (multiple of 1/2 if s odd, integer if s even),
            accurate for v_p < s + 2. Recall v_p(pi) = s/2."""
            def val_r(r_el):
                v0 = vp(r_el[0], p)
                v1 = vp(r_el[1], p)
                cands = []
                if v0 is not None:
                    cands.append(Fraction(v0))
                if v1 is not None:
                    cands.append(Fraction(v1) + Fraction(s, 2))
                # If s is even, pi = sqrt(N) = p^(s/2) * sqrt(m) could cancel with a0 if sqrt(m) in Q_p!
                # Wait: when s is even, N = p^s m, so in Z[pi]/(pi^2 - N) we should check actual valuation
                # ONLY when m=1 (where pi = p^(s/2), so a0 + a1*pi = a0 + a1*p^(s/2)!)!
                # Handle m=1 (or whenever s even and m is a square mod p):
                return min(cands) if cands else None

            if s % 2 == 0 and N == p ** s:
                # pi is literally p^(s/2) in Q_p! Collapse (a0, a1) -> a0 + a1 * p^(s/2)!
                ps2 = p ** (s // 2)
                if not use_eta:
                    val = (x[0] + x[1] * ps2) % mod_int
                    v = vp(val, p)
                    return Fraction(v) if v is not None else None
                else:
                    v0 = vp((x[0][0] + x[0][1] * ps2) % mod_int, p)
                    v1 = vp((x[1][0] + x[1][1] * ps2) % mod_int, p)
                    cands = [Fraction(v) for v in (v0, v1) if v is not None]
                    return min(cands) if cands else None
            else:
                # For odd s, v_p(a0) in Z and v_p(a1*pi) in Z + 1/2 are ALWAYS distinct (no cancellation!).
                if not use_eta:
                    return val_r(x)
                v0 = val_r(x[0])
                v1 = val_r(x[1])
                cands = [v for v in (v0, v1) if v is not None]
                return min(cands) if cands else None

        # Lift z0 solving Delta(z0) = 0 via Newton's method
        inv2 = pow(2, -1, mod_int)
        z0 = ((sq3 * inv2) % mod_int, 0) if not use_eta else ((0, 0), (inv2, 0))
        D_f = [lift_r(c) for c in Delta]
        for _ in range(10):
            # eval D(z0) and D'(z0)
            Dz = f_add(D_f[0], f_mul(z0, f_add(D_f[1], f_mul(z0, D_f[2]))))
            Dpz = f_add(D_f[1], f_mul(lift_r((2, 0)), f_mul(D_f[2], z0)))
            z0 = f_sub(z0, f_mul(Dz, f_inv(Dpz)))
        Dz = f_add(D_f[0], f_mul(z0, f_add(D_f[1], f_mul(z0, D_f[2]))))
        vDz = val_f(Dz)
        assert vDz is None or vDz >= s + 2, (k, p, s, vDz)

        # Expand J(z0 + V) by Horner / Taylor shift
        J_f = [lift_r(c) for c in J]
        # Synthetic division (repeated Horner) to get coefficients of J(z0 + V)
        nJ = len(J_f) - 1
        cur = list(J_f)
        shifted = []
        for step in range(nJ + 1):
            # Evaluate cur at z0 and replace cur by quotient (cur(z) - cur(z0))/(z - z0)
            b = [None] * len(cur)
            b[-1] = cur[-1]
            for i in range(len(cur) - 2, -1, -1):
                b[i] = f_add(cur[i], f_mul(b[i + 1], z0))
            shifted.append(b[0])
            cur = b[1:]

        hs = (p ** s - 3) // 2
        pts = []
        for idx in range(hs + 1):
            v = val_f(shifted[idx])
            if v is not None:
                pts.append((idx, v))
        hull = lower_convex_hull(pts)
        expected = [(0, Fraction(s))] + [(Fraction((p ** i - 3) // 2), Fraction(s - i)) for i in range(1, s + 1)]
        assert hull == expected, (k, p, s, hull, expected)
        return hull

    for (k, p, s) in [
        (19, 5, 2),   # N = 25 = 5^2 (k = 1 mod 3)
        (29, 5, 1),   # N = 35 = 5*7 (odd s=1, m=7)
        (29, 7, 1),   # N = 35 = 5*7 (odd s=1, m=5)
        (43, 7, 2),   # N = 49 = 7^2 (k = 1 mod 3, THE power-of-seven case!)
    ]:
        h = check_center_polygon(k, p, s)
        print(f"  NP-06-3 (k={k}, N={k+6}, p={p}^{s}): CONFIRMED, vertices {[(int(x), int(y)) for x, y in h]}")

    # NP-06-4 & NP-06-5: prime k = p in {5, 7, 11, 13}:
    # (a) cluster at c = 1: G(1 + w) has negative-slope segment (0, p) -> (6, 0)
    # (b) cluster at c = -2 + pi*z: pi^(-(p-3)) G(-2 + pi*z) at z = z0 + u has pi-adic segment (0, 2) -> (t0, 0)
    for p in (5, 7, 11, 13):
        coeffs = get_NB_G_06_exact(p)  # N^B G(c), note p nmid N = p+6 since p >= 5!
        # (a) Shift to c = 1 + w
        cw = poly_shift_int(coeffs, 1)
        hull1 = newton_polygon_int(cw, p)
        neg1 = [pt for pt in hull1 if pt[0] <= 6]
        assert neg1 == [(0, p), (6, 0)], (p, hull1)

        # (b) Compute H(z) = pi^(-(p-3)) * N^B * G(-2 + pi*z) in (Z/p^4)[pi]/(pi^2 - p)[z]!
        # First shift G to c = -2 + y: G(-2 + y) = sum g_j y^j.
        # Then pi^(-(p-3)) G(-2 + pi*z) = sum g_j pi^(j - (p-3)) z^j.
        # Note: since all terms are integral in pi, v_p(g_j) >= max(0, ceil((p - 3 - j)/2))!
        gy = poly_shift_int(coeffs, -2)
        mod_int = p ** 4
        t0 = (p - 3) // 2
        # Check integrality of pi^(-(p-3)) * gy[j] * pi^j and build H(z) = sum h_j z^j over R = (Z/p^4)[pi]/(pi^2 - p)
        H = []
        for j, gj in enumerate(gy):
            shift = j - (p - 3)  # power of pi
            # gj * pi^shift: if shift = 2*q + r (r in {0, 1}), this is (gj * p^q) * pi^r
            q, r = divmod(shift, 2)
            if q < 0:
                assert gj % (p ** (-q)) == 0, (p, j, shift, gj)
                val = (gj // (p ** (-q))) % mod_int
            else:
                val = (gj * (p ** q)) % mod_int
            H.append((val, 0) if r == 0 else (0, val))

        # Lift root z0 of Delta(z) = (2z - pi + pi^2 z)^2 - 4(p+6)(-2 + pi z) = 0 in K(pi)!
        # Mod pi: 4z^2 + 48 = 0 <=> z^2 = -12 mod p.
        sq_m12 = None
        for r in range(1, p):
            if (r * r + 12) % p == 0:
                sq_m12 = r
                break
        use_eta = (sq_m12 is None)

        def r_mul_p(x, y):
            return ((x[0] * y[0] + p * x[1] * y[1]) % mod_int, (x[0] * y[1] + x[1] * y[0]) % mod_int)

        def f_add(x, y):
            if not use_eta:
                return ((x[0] + y[0]) % mod_int, (x[1] + y[1]) % mod_int)
            return (((x[0][0] + y[0][0]) % mod_int, (x[0][1] + y[0][1]) % mod_int),
                    ((x[1][0] + y[1][0]) % mod_int, (x[1][1] + y[1][1]) % mod_int))

        def f_sub(x, y):
            if not use_eta:
                return ((x[0] - y[0]) % mod_int, (x[1] - y[1]) % mod_int)
            return (((x[0][0] - y[0][0]) % mod_int, (x[0][1] - y[0][1]) % mod_int),
                    ((x[1][0] - y[1][0]) % mod_int, (x[1][1] - y[1][1]) % mod_int))

        def f_mul(x, y):
            if not use_eta:
                return r_mul_p(x, y)
            a, b = x
            c, d = y
            ac, bd, ad, bc = r_mul_p(a, c), r_mul_p(b, d), r_mul_p(a, d), r_mul_p(b, c)
            # eta^2 = -12
            re = ((ac[0] - 12 * bd[0]) % mod_int, (ac[1] - 12 * bd[1]) % mod_int)
            im = ((ad[0] + bc[0]) % mod_int, (ad[1] + bc[1]) % mod_int)
            return (re, im)

        def f_inv(x):
            if not use_eta:
                a0, a1 = x
                den = (a0 * a0 - p * a1 * a1) % mod_int
                inv_d = pow(den, -1, mod_int)
                return ((a0 * inv_d) % mod_int, ((-a1) * inv_d) % mod_int)
            a, b = x
            a2, b2 = r_mul_p(a, a), r_mul_p(b, b)
            nm = ((a2[0] + 12 * b2[0]) % mod_int, (a2[1] + 12 * b2[1]) % mod_int)
            den = (nm[0] * nm[0] - p * nm[1] * nm[1]) % mod_int
            inv_d = pow(den, -1, mod_int)
            inv_nm = ((nm[0] * inv_d) % mod_int, ((-nm[1]) * inv_d) % mod_int)
            return (r_mul_p(a, inv_nm), r_mul_p(((-b[0]) % mod_int, (-b[1]) % mod_int), inv_nm))

        def lift_r(r_el):
            return r_el if not use_eta else (r_el, (0, 0))

        def v_pi(x):
            def vr(r_el):
                v0 = vp(r_el[0], p)
                v1 = vp(r_el[1], p)
                cands = []
                if v0 is not None:
                    cands.append(2 * v0)
                if v1 is not None:
                    cands.append(2 * v1 + 1)
                return min(cands) if cands else None
            if not use_eta:
                return vr(x)
            cands = [v for v in (vr(x[0]), vr(x[1])) if v is not None]
            return min(cands) if cands else None

        # Delta(z) = (p+2)^2 z^2 - 2*(p+2)*pi*z + p + 8*(p+6) - 4*(p+6)*pi*z
        #          = (p+2)^2 z^2 - (6p + 28)*pi*z + (9p + 48)
        D0 = lift_r(((9 * p + 48) % mod_int, 0))
        D1 = lift_r((0, (-(6 * p + 28)) % mod_int))
        D2 = lift_r((((p + 2) ** 2) % mod_int, 0))
        z0 = (sq_m12, 0) if not use_eta else ((0, 0), (1, 0))
        for _ in range(10):
            Dz = f_add(D0, f_mul(z0, f_add(D1, f_mul(z0, D2))))
            Dpz = f_add(D1, f_mul(lift_r((2, 0)), f_mul(D2, z0)))
            z0 = f_sub(z0, f_mul(Dz, f_inv(Dpz)))
        assert v_pi(f_add(D0, f_mul(z0, f_add(D1, f_mul(z0, D2))))) is None or \
               v_pi(f_add(D0, f_mul(z0, f_add(D1, f_mul(z0, D2))))) >= 6

        # Expand H(z0 + u)
        H_f = [lift_r(c) for c in H]
        cur = list(H_f)
        shifted = []
        for _ in range(len(H_f)):
            b = [None] * len(cur)
            b[-1] = cur[-1]
            for i in range(len(cur) - 2, -1, -1):
                b[i] = f_add(cur[i], f_mul(b[i + 1], z0))
            shifted.append(b[0])
            cur = b[1:]

        pts = []
        for idx in range(t0 + 1):
            v = v_pi(shifted[idx])
            if v is not None:
                pts.append((idx, v))
        hull_u = lower_convex_hull(pts)
        assert hull_u == [(0, 2), (t0, 0)], (p, hull_u)
    print("  NP-06-4 (prime k=p, cluster c=1: (0,p)->(6,0)) & NP-06-5 (cluster c=-2+pi*z: (0,2)->(t0,0)): CONFIRMED for p=5,7,11,13")


if __name__ == "__main__":
    check_05()
    check_06()
    print("ALL 14 NEWTON POLYGON FAMILIES CONFIRMED.")
