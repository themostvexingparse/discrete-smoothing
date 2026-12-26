# Check of the arithmetic notes 03 to 08 by an AI system

This is not a review by a specialist.

Reviewer's labels: **by hand**, **computer algebra** (sympy / own Gröbner or factorisation, code in `reviews/code/`), **numerical**. Status words: **confirmed**, **repaired** (fix written out), **gap** (exact step, why, counterexample if any, dependants), **not checked** (stated plainly).

Process note: for note 04 I read the whole file in one go, so my own attempt at each statement was made from the statement and the setup only, after reading, not strictly before. For 05 to 08 the statements were read first and my checks were made before reading the proofs in detail. Literature: no source was opened in this session, so every literature comparison is "not accessed".

## Step 03: marked trees and rational factors (class 1)

- **k = 2 orbit count, n = 1 and n = 2** (computer algebra, `reviews/code/rev_class1_eliminant.py`): eliminant degrees 2 and 3, squarefree, factor degrees [2] and [1, 2]. Predicted by the note: φ(8)/2 = 2 for b = 2; φ(12)/2 = 2 and φ(4)/2 = 1 for b = 3. **Confirmed for these two cases.** n = 3, 4 at k = 2: not finished (my Gröbner run timed out); the note's own test is not repeated.
- **Class 1, k = 1 to 3 with n = 1** (computer algebra, same script): factor degrees [3] for k = 3, n = 1, consistent with B = C(k+m−1, m) = 3.
- **Tree bijection** (arm lengths ℓ_i = 2a_i + 1, weak compositions): **not checked by hand** in full; I checked only the count B = C(k+m−1,m) against the computed eliminants, which agrees.
- **Even-k invariants** (Chebyshev path, f(0) = cos(ℓ₁π/G), local degree k/2): **not checked**.
- **Pakovich citation** (arXiv:math/0401201, Thm 1.1, Cor 1.1): **not accessed**.
- **Minor point, not resolved:** "the two endpoints must be over 1 because ... the path has even length" needs the parity argument written out.

Verdict: **confirmed for k = 2, n = 1, 2 by computer algebra; the bijection and even-k invariants remain unchecked.**

## Step 04: factor counts by critical profiles (Goulden–Jackson)

Statement attempt (from the statement only): the cover P of degree b with one point over ∞; the count W(u) = b^{r−1} (d!/m!) ∏_ζ (b−u_ζ−1)!/(u_ζ!(b−2u_ζ)!) × (b−2u₁ if e=0). I checked this against the division system in the case r = 1, e = 0: it reduces to C(k+m−1, m), which equals the computed eliminant degrees above (k = 2, n = 1: 2; k = 2, n = 2: 3; k = 3, n = 1: 3). **Confirmed for r = 1, e = 0** (computer algebra + hand).

- **Riemann–Hurwitz / defect count:** the finite defect is Σ(b − ℓ_j) = b − (1+d) + d = b − 1 (fiber over 0 has d+1 points; fiber over ζ has b − u_ζ points). **Confirmed by hand.**
- **Goulden–Jackson count** b^r ∏_j (ℓ_j−1)!/∏_s m_{j,s}! for tuples with fixed full-cycle product (`reviews/code/rev_gj_tuples.py`, brute force in S_b): five cases with defect exactly b−1 all **MATCH** (b = 3, 4, 6; r = 1 and r = 2; both orders of the factors give the same count). Two test inputs of mine did not satisfy the defect hypothesis and were skipped. **Confirmed by computer algebra.** The theorem number (Goulden–Jackson 1992 Thm 3.2) was **not accessed**; the formula itself is confirmed numerically.
- **Marking and the factor d!/m!:** checked by hand for (a) k/r ≠ h/r (unmarked factor is already d!/m!), (b) k/r = h/r (marking one of m+1 equal cycles multiplies by m+1), (c) e = 1 with both distinguished points labelled (for k = 2, r = 2: unmarked (m+1)/2, times 2 for ordered marking, gives m+1 = d!/m!). **Confirmed by hand.**
- **Centralizer acts freely after marking; division by b:** outline accepted. **Confirmed in outline.**
- **Rule for e = 0, r = 4 (the i ↔ −i pairing gives 2W, field contains i):** the argument via Σ_{D(ρ)=0} P(ρ) = (u₁−u₋₁) + i(u_i − u_{−i}) is a Gaussian integer in K_Q with nonzero imaginary part, hence i ∈ K_Q. **Confirmed by hand.**
- **Class 2 at even order, |U| = C(a+m−1, m):** from W with r = 2, e = 0, d = m, b = a + 2m: (b−d−1)!/(m!(b−2d−1)!) = C(a+m−1,m). **Confirmed by hand.** Check: a = 2, m = 1 gives 2, matching the two odd ℓ in (0,4).
- **Y(U) = square of class 1 Y:** F₂ = F₁² and D₂ = 2D₁ for e = 0, so Y₂ = Y₁². **Confirmed by hand.** The "conversely" direction (class 2 solutions in U come from class 1) is stated in one line; I accept it as a sketch.
- **Degree bound [Q(C²):Q] ≤ |U|:** Y is Galois-equivariant, so deg Y(Q*) ≤ orbit of Q* ≤ |U|. **Confirmed by hand.**
- **Order four (e = 0, path tree, Chebyshev form):**
  - Y = (16/[t²]P)² and [t²]P = b²(1−c)/(4(1+c)): checked by hand (T''(c) = b²/(1−c²) at the interior critical point c of T_b, where T'(c) = 0 and T(c) = −1).
  - Y = (64(1+c)/(b²(1−c)))² and C² = (64/b² tan²(π/2b))², matching the introduction's C_{4,n,2} = 64/(n+2)² tan²(π/(2n+4)). **Confirmed by hand.**
  - Strict monotonicity in c, separation, and Q(Y) = Q(c): **confirmed by hand.**
  - Orbit sizes φ(2b/s)/2 for odd s | b, s < b: for b = 6 the odd ℓ in (0,6) are 1, 3, 5, with orbit sizes 2 (s = 1), 1 (s = 3), summing to m+1 = 3. **Confirmed for b = 6** (hand).
  - **Not checked:** the claim that the path-tree step gives a Chebyshev polynomial relies on the classical uniqueness of the path tree (Lando–Zvonkin §2.2 — **not accessed**). In the case e = 0 I verified that all points over 0 have index 2 and over +1 only two simple points remain, so the tree is a path. For **e = 1** I did not check the ramification at t = 1; the statement "all finite ramification simple over 0 and 1" is not verified there.
  - GGM26 Theorem 1.4 (arXiv:2604.25074): **not accessed.**

Verdict: the Goulden–Jackson count, the marking, the Galois rules for profiles, and the order-four formulas are **confirmed**. The order-four path step is confirmed for e = 0; for e = 1 it is **not checked**.

## Step 05: one free zero (h = 2 class 1 n = 1; h = 4 class 2 n = 2)

- **Equation (h^h x^N = (Nx−k)^h, x ≠ 1):** re-derived by hand from F = t^k(t−c)^h with critical point x = kc/N. **Confirmed by hand.**
- **Factor-degree table** (`reviews/code/rev_one_free_zero.py`): the degrees of the factors of (N x − k)^h − h^h x^N divided by (x−1)², for k = 1 to 12 and both h = 2 and h = 4, match the table row for row (k odd: k+h−2, irreducible; h=2, k=2a: a−1, a+1; h=4, k=2a, a odd: a, a+2; h=4, k=4a: a−1, a+1, 2(a+1)). **Confirmed by computer algebra for k ≤ 12.** The "sharp degree" column was **not checked**.
- **Odd-order f(z) irreducible** (computer algebra, odd k ≤ 13, both h): one irreducible factor in every case. **Confirmed for k ≤ 13.** The general Newton/Eisenstein argument was **not re-derived**.
- **Separating value (Y determined by w, the Galois argument with μ and roots of unity mod p, 2-adic step):** **not checked**.
- **Prime-order symmetric group S_k (class 1, h=2) and S_{k+2} (class 2, h=4):** the local factorisation is consistent with the table; the transposition/Jordan steps were read but **not verified computationally**. The Jordan step for h = 4 (expected count 9/(p+1) < 1) was read; **not checked**.
- **Density (5/6 exponent):** g multiplicative with g(p) = 0 and g(p^j)/p^j ≤ p^{−(j+1)/2} gives Σ_p convergence; Σ_{n≤T} √J(n) = O(T). Failure of the test gives J(a+1)²J(a) ≥ 4a ≥ 2T, so one of J(a+1), J(a) is ≥ (2T)^{1/3}; counting a with J(a) ≥ X ≤ Σ√J/√X = O(T)/T^{1/6} = O(T^{5/6}). **Confirmed by hand.** The inequality 4ρ(a) > V² implies the test (since t(V−t) ≤ V²/4 < ρ(a) for 0 < t < V): **confirmed by hand.**

Verdict: table **confirmed for k ≤ 12**; density **confirmed by hand**; separation and group steps **not checked**.

## Step 06: width three in class 2 at odd orders

**Not reviewed in this session.** The task excluded its Newton polygons (independently checked in `reviews/newton-05-06.md`, reported as all 14 confirmed; I did not open that file). The group-theoretic steps (inertia, Jordan) were **not checked**.

## Step 07: one orbit at width two in class 1 when k+4 is prime; separation

- **Count:** k(k+1)/2 = C(N−d−1, m) with N = k+4, d = m = 2. **Confirmed by hand.**
- **G is a polynomial of degree k+1 and its roots are the c-values** (`reviews/code/rev_two_free_zeros.py`): α = remainder of F modulo D over Q(c); the discriminant (k+2)²(1+c)² − 4kpc divides the numerator (checked for k = 3, 5, 7, 9); quotient degree k+1. **Confirmed by computer algebra.**
- **Irreducibility of G over Q for k = 3, 5, 7, 9:** single irreducible factor of degree k+1 in each case. **Confirmed by computer algebra.** This means the c-values form one Galois orbit for these k. The general-prime argument (transitivity on unmarked classes via v(Δ)=1/b) is **not verified computationally**; I read it and found the internal consistency: E(z₀) reduction −2^{p−3}/6, v(Δ) = 1/b, δ^{p−3}/p ≡ 1/6. **Read, not verified.**
- **Marks transitive over Q(c) (2-adic, v₂(λ) = 2/k):** **not checked** numerically. The argument that [K(λ):K] ≥ k from a valuation with denominator k is sound given the valuation.
- **Separation of squared values (the step "(1−μλ)(1−μλ/c′) = ±(1−λ)(1−λ/c) must agree identically"):** the argument is **correct**: both sides are quadratic in λ over K, and λ has degree k ≥ 3 over K, so a quadratic vanishing at λ is zero. **Confirmed by hand**, conditional on [K(λ):K] = k.
- **Formula Y = 4^k((λ−1)(λ−c)/c)²:** **not checked** (depends on the normalisation of λ, which I did not reconstruct).
- **Literature (Kochetkov arXiv:1711.03393, Zapponi):** **not accessed.**

Verdict: the orbit for these k is **confirmed by computer algebra for k = 3, 5, 7, 9** (c-level); the general p-adic and 2-adic arguments are **read and internally consistent, not verified**; the separation argument is **confirmed by hand**.

## Step 08: width two in class 1 for almost all odd orders

- **Reciprocal polynomial W(z) = k(z^N−1) − N(z^m−z²):** root 1 of multiplicity exactly 3, W(−1) = 8, P = W/(z−1)³ of degree k+1 (`reviews/code/rev_density_two.py`). **Confirmed by computer algebra for odd k from 3 to 41.**
- **Irreducibility of P** (the note: "irreducible at every odd order 3 to 301"): irreducible for every odd k from 3 to 41 (computer algebra). The range 43 to 301 was **not checked** by me.
- **Reduction table for p | N, p | m, p | k:** verified by hand. For p | m the reduction is −2(z^m−1)(z²+1) only after using N = m+2 as an exponent (not a coefficient); the correction identity W + 2(z²+1)(z^m−1) = m(z^{m+2}−z^m+z²−1) holds exactly. **Confirmed by hand.**
- **Newton polygon at p^s ∥ k:** two roots of valuation s/2, two of valuation −s/2, rest units. **Confirmed by hand.** Consequence: k⁴ C_A C_B integral. **Confirmed by hand.**
- **Real roots:** W(−r)/k = −(r²−a)r^{k+2} + ar² − 1 with a = N/k, r = 1+8/k; r²−a ≥ 12/k, r^{k+2} ≥ 9 (Bernoulli), ar²−1 < 21/k for k ≥ 1024, so W(−r) < 0; root ρ ∈ (1, r), ρ⁴ − 1 < 40/k. **Confirmed by hand.**
- **Trace logic:** if C_A C_B ≠ 0 then |C_AC_B| ≥ R(k+4)²R(k+2)²S(k)³/k⁴ > (k+1)² under the criterion, contradicting |C_AC_B| ≤ (k+1)². The resultant bound |Res(f_A, z⁴−1)| ≤ k⁴(40/k)^{14} = 40^{14}/k^{10} < 1 for k ≥ 1024 (40^{14} ≈ 2.7·10²² < 2^{100} ≤ k^{10}). **Confirmed by hand.**
- **Cardinality |A| ≥ p−3 ≥ 14 via the Eisenstein cluster at residue 1:** logic **confirmed by hand** (A takes all or none of the cluster; otherwise a nonempty multiple of p). The detailed p-adic cluster computations (valuation of coefficients, the binomial identities) were **not re-derived**.
- **Density (O(T^{11/12})):** J(k)³J(k+2)J(k+4) ≥ √k from the criterion's failure; max J ≥ k^{1/10}; the count with J(k) ≥ X is O(T/X^{5/6}) = O(T^{11/12}); Σ J^{5/6} = O(T) by the Euler product with g(p^j)/p^j ≤ p^{−(j+5)/6}, convergent since Σ p^{−7/6} < ∞. **Confirmed by hand.**
- **Numerical claims** (8053 of 9488 orders pass the explicit test; orders 1031, 1033, 1111): **not checked.**
- **Literature (Borisov–Filaseta–Lam–Trifonov, Thm 4 of §6; Gutkin):** **not accessed.** The cited Theorem 1 of BFLT for S: **not accessed.**

Verdict: the reciprocal polynomial, reduction table, real-root estimates, trace logic, and density exponents are **confirmed**. The explicit criterion's valuation details and the numerical statements are **not checked** in full.

## Shared lemmas

The following are used by several notes and can be proved once. Labels indicate what I verified.

**L1 (Newton polygon, segment degrees).** Let f ∈ Q_p[z] and let a segment of its Newton polygon have slope −a/b in lowest terms and horizontal length ℓ. Then every irreducible local factor whose roots lie on this segment has degree divisible by b, and the number of roots it takes from the segment is a multiple of b. *Used in 05 (odd orders, prime order), 07 (p-adic unmarked classes), 08 (clusters).* Status: standard Newton-polygon theorem; **applied consistently by hand; not re-proved.**

**L2 (Ramification bounds degree).** If α has valuation v(α) with denominator e over an unramified base K ⊂ Q_p-bar, then [K(α):K] ≥ e. *Used in 05 (k-denominators), 07 (v₂(λ) = 2/k gives degree k over Q(c), and v(Δ)=1/b gives degree ≥ b).* Status: **confirmed by hand.**

**L3 (Low-degree vanishing).** If α has degree k over a field K and a polynomial over K of degree < k vanishes at α, then the polynomial is zero. *Used in 07 (separation of squared values).* Status: **confirmed by hand.**

**L4 (Resultant bound for root sets).** For a primitive integer polynomial f with root set A (no element a fourth root of unity) and leading coefficient d_A, the integer Res(f, z⁴−1) = ±d_A⁴ ∏_{α∈A}(α⁴−1) is nonzero, so |d_A|⁴ ∏_{α∈A}|1−α⁴| ≥ 1. *Used in 08.* Status: **confirmed by hand.**

**L5 (Dyadic averaging lemma).** Let J(n) = n/R(n) (R = radical) or the odd-prime/2-part variant. If √J or J^{5/6} is written as Σ_{d|n} g(d) with g multiplicative, g(p) = 0, and g(p^j)/p^j ≤ p^{−1−δ} for j ≥ 2 with δ > 0 summable over primes, then Σ_{n≤T} J(n)^θ = O(T). Used in 05 (θ = 1/2) and 08 (θ = 5/6). Status: **confirmed by hand** for both θ; the 08 version needs Σ_p p^{−7/6} < ∞, which holds.

**L6 (Trace positivity on the unit circle).** For a root set closed under inversion and complex conjugation, Σ(1−α⁴) over a pair {α, ᾱ} with |α|=1 equals |1−α⁴|² ≥ 0, with equality iff α⁴ = 1. *Used in 08.* Status: **confirmed by hand.**

**L7 (Goulden–Jackson count).** For minimal factorisations of a fixed full b-cycle into factors of cycle types λ_j with Σ_j(b−ℓ_j) = b−1, the number of tuples is b^{r} ∏_j (ℓ_j−1)!/∏_s m_{j,s}!. *Used in 04.* Status: **confirmed numerically** (brute force, five cases); theorem reference **not accessed**.

**L8 (Path trees are Chebyshev).** A polynomial whose plane tree is a path is an affine change of a Chebyshev polynomial. *Used in 04 (order four).* Status: **classical; not accessed; not re-proved.**

## Summary of gaps and unchecked points

- No gap found that makes a published theorem false.
- Not checked: note 03 bijection and even-k invariants; note 04 e = 1 path step; note 05 separation and group steps; note 06 entirely; note 07 2-adic and Y normalisation; note 08 explicit-criterion counts and the cluster details.
- Literature: none of the listed sources (Zapponi, Kochetkov, Adrianov, Pakovich, Borisov, Filaseta, Lam, Trifonov, Goulden–Jackson) was opened in this session. All comparisons are "not accessed".
