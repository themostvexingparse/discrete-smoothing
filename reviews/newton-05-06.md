# Check of the Newton polygon steps in Notes 05 and 06 by an AI system

**Checked by:** an AI system (it did not write `05-one-free-zero.md` or `06-width-three.md`).  
**Scope:** Every Newton polygon and Eisenstein / local-valuation polygon argument in `open-questions/05-one-free-zero.md` (9 polygon families) and `open-questions/06-width-three.md` (5 polygon families).  
**Method:** Independent recomputation of coefficients, vertices, slopes, and local factor conclusions by hand, cross-checked by an independent Python script [`reviews/code/check_newton_05_06.py`](code/check_newton_05_06.py) that computes exact lower convex hulls directly from the defining polynomials without using `numerics/`.

**Summary verdict:** **All 14 Newton polygon steps (9 in Note 05, 5 in Note 06) are CONFIRMED.** No errors were found in any vertex, slope, valuation bound, or local factor degree conclusion.

Convention used throughout: for a polynomial $\sum_{j=0}^d c_j X^j$ over a local field with valuation $v$, the lower Newton polygon is the lower convex hull of $\lbrace (j, v(c_j)) : c_j \ne 0 \rbrace$; a segment of horizontal length $\ell$ and slope $m$ corresponds to $\ell$ roots of valuation $-m$.

---

## Part I: `open-questions/05-one-free-zero.md`

### NP-05-1 — Odd orders, $h=2$, reciprocal Eisenstein at $p=2$ (Section "Odd orders")

* **Polynomial:** $f(z) = \dfrac{2 z^{k+2} - (k+2) z^2 + k}{(z-1)^2}$ for odd $k \ge 1$ (degree $k$), and its reciprocal $z^k f(1/z)$, over $\mathbb Q_2$ with $v_2(2) = 1$.
* **Endpoints and slopes:**
  - Expanding $(z-1)^2 \sum_{j=0}^k c_j z^j = 2 z^{k+2} - (k+2) z^2 + k$ gives exact coefficients $c_0 = k$ and $c_j = 2(k+1-j)$ for $1 \le j \le k$.
  - Valuations of $f(z)$: $v_2(c_0) = 0$ ($k$ odd), $v_2(c_j) = 1 + v_2(k+1-j) \ge 1$ for $1 \le j \le k-1$, and $v_2(c_k) = v_2(2) = 1$.
  - Lower Newton polygon of $f(z)$: single segment $(0, 0) \to (k, 1)$, length $k$, slope $+1/k$ (every intermediate point has height $\ge 1 > j/k$).
  - Reciprocal $z^k f(1/z)$: single segment $(0, 1) \to (k, 0)$, length $k$, slope $-1/k$ (Eisenstein at $2$).
* **Claim drawn:** $f$ is irreducible over $\mathbb Q$ (single local factor of degree $k$ over $\mathbb Q_2$; all $k$ roots have $v_2(z) = -1/k$).
* **Independent check:** Hand formula above + script verified exact lower convex hulls of $f(z)$ and $z^k f(1/z)$ for $k \in \lbrace 1, 3, 5, 7, 9, 15, 21 \rbrace$.
* **Verdict:** **CONFIRMED.**

### NP-05-2 — Odd orders, $h=4, k=1$, Eisenstein at $p=5$ (Section "Odd orders")

* **Polynomial:** $f_1(z+1)$ where $f_1(z) = \dfrac{4 z^5 - 5 z^4 + 1}{(z-1)^2} = 4 z^3 + 3 z^2 + 2 z + 1$, over $\mathbb Q_5$ with $v_5(5) = 1$.
* **Endpoints and slopes:**
  - Direct expansion: $f_1(z+1) = 4 z^3 + 15 z^2 + 20 z + 10$.
  - Valuations at $5$: $(0, 1), (1, 1), (2, 1), (3, 0)$.
  - Lower Newton polygon: single segment $(0, 1) \to (3, 0)$, length $3$, slope $-1/3$ (Eisenstein at $5$).
* **Claim drawn:** $f_1$ is irreducible of degree $3$ over $\mathbb Q$.
* **Independent check:** By hand and script.
* **Verdict:** **CONFIRMED.**

### NP-05-3 — Odd orders, $h=4$, odd $k \ge 3$, $2$-adic polygon of $f(z)$ (Section "Odd orders")

* **Polynomial:** $f(z) = \dfrac{4 z^{k+4} - (k+4) z^4 + k}{(z-1)^2}$ of degree $k+2$, over $\mathbb Q_2$ with $v_2(2) = 1$.
* **Endpoints and slopes:**
  - Direct coefficient recursion from $(z-1)^2 \sum_{j=0}^{k+2} c_j z^j = 4 z^{k+4} - (k+4) z^4 + k$ gives:
    $c_0 = k$, $c_1 = 2k$, $c_2 = 3k$, and $c_j = 4(k+3-j)$ for $3 \le j \le k+2$.
  - Valuations at $2$: $v_2(c_0) = 0$, $v_2(c_1) = 1$, $v_2(c_2) = 0$, $v_2(c_j) \ge 2$ for $3 \le j \le k+1$, and $v_2(c_{k+2}) = v_2(4) = 2$.
  - For $3 \le j \le k+1$, the line joining $(2, 0)$ to $(k+2, 2)$ has height $2(j-2)/k < 2 \le v_2(c_j)$.
  - Lower Newton polygon: vertices $(0, 0) \to (2, 0) \to (k+2, 2)$.
    - Segment 1: length $2$, slope $0$ ($2$ roots of $2$-adic valuation $0$, reducing to $1$ since $f(z) \equiv 1 + z^2 = (z+1)^2 \pmod 2$).
    - Segment 2: length $k$, slope $+2/k$ ($k$ roots of $2$-adic valuation $-2/k$).
* **Claim drawn:** Because $k$ is odd, $\gcd(2, k) = 1$, so the second segment belongs to a single irreducible local factor of degree $k$ over $\mathbb Q_2$; any proper global factor must divide the complementary degree-$2$ factor of $2$-adic units.
* **Independent check:** Hand formula + script verified exact hull $(0,0)\to(2,0)\to(k+2,2)$ for $k \in \lbrace 3, 5, 7, 9, 15, 21 \rbrace$.
* **Verdict:** **CONFIRMED.**

### NP-05-4 — Prime order $k = p$, $h = 2$, Eisenstein clusters at $z=0$ and $z=1$ (Section "Odd orders")

* **Polynomial:** $f(z) = \dfrac{2 z^{p+2} - (p+2) z^2 + p}{(z-1)^2}$ for odd prime $p$, over $\mathbb Q_p$ with $v_p(p) = 1$.
* **Endpoints and slopes:**
  - Modulo $p$: $f(z) \equiv 2 z^2 (z-1)^{p-2} \pmod p$, separating into coprime Hensel factors $g_0$ (degree $2$, at $0$) and $g_1$ (degree $p-2$, at $1$).
  - At $z=0$: $f(0) = p$ ($v_p = 1$) while $g_1(0) \equiv -2$ is a unit; thus $g_0(z)$ has vertices $(0, 1) \to (2, 0)$, length $2$, slope $-1/2$.
  - At $z=1$: $f(1) = p(p+2)$ ($v_p = 1$ since $p$ is odd) while $g_0(1) \equiv 1$ is a unit; thus $g_1(1+w)$ has vertices $(0, 1) \to (p-2, 0)$, length $p-2$, slope $-1/(p-2)$ (including the edge case $p=3$, where $p-2 = 1$).
* **Claim drawn:** Both local factors are tame and totally ramified (Eisenstein after translation), of degrees $2$ and $p-2$; tame inertia acts as a $2$-cycle and a disjoint $(p-2)$-cycle.
* **Independent check:** Hand proof + script verified the negative-slope polygons of $f(z)$ and $f(1+w)$ at $p \in \lbrace 3, 5, 7, 11, 13 \rbrace$.
* **Verdict:** **CONFIRMED.**

### NP-05-5 — Prime order $k = p$, $h = 4$, Eisenstein clusters at $z=0$ and $z=1$ (Section "Prime order for class 2 at width two")

* **Polynomial:** $f(z) = \dfrac{4 z^{p+4} - (p+4) z^4 + p}{(z-1)^2}$ for odd prime $p$, over $\mathbb Q_p$ with $v_p(p) = 1$.
* **Endpoints and slopes:**
  - Modulo $p$: $f(z) \equiv 4 z^4 (z-1)^{p-2} \pmod p$, separating into Hensel factors $g_0$ (degree $4$, at $0$) and $g_1$ (degree $p-2$, at $1$).
  - At $z=0$: $f(0) = p$ ($v_p = 1$) and $g_1(0) \equiv -4$ is a unit ($p$ odd); $g_0(z)$ has vertices $(0, 1) \to (4, 0)$, length $4$, slope $-1/4$.
  - At $z=1$: $f(1) = 2p(p+4)$ ($v_p = 1$ since $p$ is odd) and $g_0(1) \equiv 1$ is a unit; $g_1(1+w)$ has vertices $(0, 1) \to (p-2, 0)$, length $p-2$, slope $-1/(p-2)$.
* **Claim drawn:** Both Hensel factors are Eisenstein after translation, tame and totally ramified, giving tame inertia cycle lengths $4$ and $p-2$.
* **Independent check:** Hand proof + script verified the negative-slope polygons of $f(z)$ and $f(1+w)$ at $p \in \lbrace 3, 5, 7, 11, 13 \rbrace$.
* **Verdict:** **CONFIRMED.**

### NP-05-6 — Class 2, $k = 2a$ with $a$ odd, minus-side polynomial (Section "Class 2 with twice an odd order")

* **Polynomial:** $g(z) = 2 z^{a+2} - (a+2) z^2 - a$ (degree $a+2$, $a$ odd).
* **Subcase (a) — $a \in \lbrace 1, 3, 5 \rbrace$, prime $p = a+2 \in \lbrace 3, 5, 7 \rbrace$:**
  - Translated polynomial $g(w - 1) = 2(w-1)^p - p(w-1)^2 - (p-2)$.
  - Modulo $p$: $g(w-1) \equiv 2 w^p \pmod p$ (leading coefficient $2$ is a unit for odd $p$). Constant term $g(-1) = -2 - p - (p-2) = -2p$ has $v_p = 1$.
  - Lower Newton polygon: single segment $(0, 1) \to (p, 0)$, length $p$, slope $-1/p$ (Eisenstein at $p$).
  - Claim drawn: $g$ is irreducible of degree $a+2$ for $a = 1, 3, 5$.
* **Subcase (b) — odd $a \ge 7$, at $p = 2$:**
  - Coefficients of $g(z)$: $c_0 = -a$ ($v_2 = 0$), $c_2 = -(a+2)$ ($v_2 = 0$), $c_{a+2} = 2$ ($v_2 = 1$), all other coefficients $0$.
  - Lower Newton polygon: vertices $(0, 0) \to (2, 0) \to (a+2, 1)$.
    - Segment 1: length $2$, slope $0$ ($2$ unit roots).
    - Segment 2: length $a$, slope $+1/a$ ($a$ roots of valuation $-1/a$).
  - Claim drawn: Segment 2 gives a single irreducible local factor of degree $a$ over $\mathbb Q_2$, so any proper global factor divides the complementary degree-$2$ factor of $2$-adic units.
* **Independent check:** Hand proof + script verified both subcases ($a = 1, 3, 5$ at $p = a+2$ and $a = 7, 9, 11, 13, 15$ at $p = 2$).
* **Verdict:** **CONFIRMED.**

### NP-05-7 — Orders divisible by $h$, $S(x+1)$ Eisenstein at odd prime $M$ (Section "Orders divisible by h")

* **Polynomial:** $S(x+1)$ where $S(x) = \dfrac{x^M - M x + (M-1)}{(x-1)^2}$ (degree $M-2$) for an odd prime $M$, over $\mathbb Q_M$ with $v_M(M) = 1$.
* **Endpoints and slopes:**
  - Direct binomial expansion: $x^2 S(x+1) = (x+1)^M - M(x+1) + (M-1) = \sum_{r=2}^M \binom{M}{r} x^r$, so $S(x+1) = \sum_{j=0}^{M-2} \binom{M}{j+2} x^j$.
  - Constant term $\binom{M}{2} = M(M-1)/2$ has $v_M = 1$ (since $M$ is odd); intermediate terms have $v_M \ge 1$; leading coefficient $\binom{M}{M} = 1$ has $v_M = 0$.
  - Lower Newton polygon: single segment $(0, 1) \to (M-2, 0)$, length $M-2$, slope $-1/(M-2)$ (Eisenstein at $M$).
* **Claim drawn:** $S$ is irreducible of degree $M-2$ when $M$ is an odd prime.
* **Independent check:** Hand proof + script verified exact hull $(0, 1) \to (M-2, 0)$ for $M \in \lbrace 3, 5, 7, 11, 13, 17 \rbrace$.
* **Verdict:** **CONFIRMED.**

### NP-05-8 — Orders divisible by $h$, $P_\xi(\alpha + Z)$ at an odd prime $p$ dividing $M$ or $a$ (Section "Proof of the test")

* **Polynomial:** $P_\xi(\alpha + Z)$ where $P_\xi(x) = \xi x^M - M x + a$, $M = a+1$, $\xi \in \lbrace -1, i \rbrace$, over a finite unramified extension $K$ of $\mathbb Q_p$ (containing $\xi$ and all roots of unity $\alpha$ of order prime to $p$ satisfying $\xi \alpha^n = 1$, where $n = p^s u$ with $p \nmid u$ is the member of $\lbrace M, a \rbrace$ divisible by $p$). Normalization $v(p) = 1$, value group $\mathbb Z$.
* **Endpoints and slopes:**
  - Because $p$ is odd and $\xi \in \lbrace -1, i \rbrace$, $\xi \not\equiv 1 \pmod p$, so $\alpha \not\equiv 1 \pmod p$.
  - Constant term ($j = 0$): $P_\xi(\alpha) = n(1 - \alpha)$ in both cases $n = M$ and $n = a$, so $v(c_0) = s$.
  - Linear term ($j = 1$): $P_\xi'(\alpha) = M(\alpha^{-1} - 1)$ has $v(c_1) = s$ when $n = M$, and $P_\xi'(\alpha) = 0$ when $n = a$.
  - Higher terms ($2 \le j \le p^s$): $c_j = \xi \binom{M}{j} \alpha^{M-j}$.
    - If $n = M$: $\binom{M}{j} = \frac{M}{j}\binom{M-1}{j-1}$ with $v_p\binom{M-1}{j-1} = 0$ for $j \le p^s$, so $v(c_j) = s - v_p(j)$.
    - If $n = a$: $\binom{a+1}{j} = \frac{(a+1)a}{j(j-1)}\binom{a-1}{j-2}$ with $v_p\binom{a-1}{j-2} = 0$ for $j \le p^s$ and $p \nmid (a+1)$, so $v(c_j) = s - v_p(j) - v_p(j-1)$. Note that although $j = p^i + 1$ also has valuation $s - i$, it lies strictly to the right of $(p^i, s-i)$ at the same height, hence strictly above the next segment; and for $p^{i-1} < j < p^i$, at most one of $j, j-1$ is divisible by $p$ and both are $< p^i$, so $v(c_j) \ge s - (i-1)$.
  - Negative-slope lower Newton polygon in both cases: vertices $(0, s) \to (p, s-1) \to (p^2, s-2) \to \cdots \to (p^s, 0)$.
    - Segment 1: length $p$, drop $1$, slope $-1/p$.
    - Segment $i$ ($2 \le i \le s$): length $p^{i-1}(p-1)$, drop $1$, slope $-1/(p^{i-1}(p-1))$.
    - Slopes are strictly increasing since $p < p(p-1) < p^2(p-1) < \cdots$ for odd $p \ge 3$.
* **Claim drawn:** Every root in each nonzero cluster has valuation denominator divisible by $p$ over the unramified field $K$, so any factor over $K$ (and hence over $\mathbb Q$ or $\mathbb Q(i)$) takes a multiple of $p$ roots from every nonzero cluster. Accounting for the single simple root at $0$ when $n = a$ (and no root at $0$ when $n = M$) yields $p \mid D$ if $p \mid M$ and $D \equiv 0, 1 \pmod p$ if $p \mid a$.
* **Independent check:** Hand proof + script verified exact hulls in cyclotomic rings $\mathbb Z[\zeta]/(p^{s+2})$ for both $\xi = -1, i$, both $n = M, a$, $p \in \lbrace 3, 5 \rbrace$, $s \in \lbrace 1, 2, 3 \rbrace$, and nontrivial $u \in \lbrace 1, 2, 3 \rbrace$.
* **Verdict:** **CONFIRMED.**

### NP-05-9 — Orders divisible by $h$, $P_\xi(\alpha + Z)$ at $p = 2$ (Section "Proof of the test")

* **Polynomial:** $P_\xi(\alpha + Z)$ with $n = 2^s u$ ($u$ odd) the even member of $\lbrace M, a \rbrace$, $\alpha^u = 1$, over an unramified extension $K$ of $\mathbb Q_2$ (when $\xi = -1$, uniformizer $\varpi = 2$, $v_\varpi(2) = 1$) or of $\mathbb Q_2(i)$ (when $\xi = i$, uniformizer $\varpi = 1 - i$, $v_\varpi(2) = 2$).
* **Endpoints and slopes:**
  - Constant term: $P_\xi(\alpha) = \xi - 1 + M(1-\alpha)$ for $n = M$, and $P_\xi(\alpha) = (\xi - 1)\alpha + a(1-\alpha)$ for $n = a$.
    - For $\xi = i$: $v_\varpi(\xi - 1) = 1$ while $v_\varpi(n) \ge 2$, so $v_\varpi(P_i(\alpha)) = 1$.
    - For $\xi = -1$ and $s > 1$: $v_2(-2) = 1$ while $v_2(n) \ge 2$, so $v_2(P_{-1}(\alpha)) = 1$.
    - For $\xi = -1$ and $s = 1$ ($n = 2u$, $u$ odd): $P_{-1}(\alpha)/2 = -1 + u(1-\alpha) \equiv \alpha \not\equiv 0 \pmod 2$ for $n = M$, and $P_{-1}(\alpha)/2 = -\alpha + u(1-\alpha) \equiv 1 \pmod 2$ for $n = a$ (including $\alpha = 1$). Hence $v_2(P_{-1}(\alpha)) = 1$ in all cases.
  - Reduction modulo $\varpi$: $P_\xi(x) \equiv (x^u + 1)^{2^s}$ (for $n = M$) or $x(x^u + 1)^{2^s}$ (for $n = a$), so the coefficients of $Z^1, \ldots, Z^{2^s - 1}$ in $P_\xi(\alpha + Z)$ have $v_\varpi \ge 1$ and the coefficient of $Z^{2^s}$ is a unit ($v_\varpi = 0$).
  - Negative-slope lower Newton polygon: single segment $(0, 1) \to (2^s, 0)$, length $2^s$, slope $-1/2^s$ (Eisenstein of degree $2^s$).
* **Claim drawn:** Each nonzero cluster is irreducible of degree $2^s$ over $K$, so any global factor takes a multiple of $2^s$ roots from the nonzero clusters; hence $2^s \mid D$ if $2^s \parallel M$ and $D \equiv 0, 1 \pmod{2^s}$ if $2^s \parallel a$.
* **Independent check:** Hand proof + script verified all 20 combinations of $\xi \in \lbrace -1, i \rbrace$, $n \in \lbrace M, a \rbrace$, $s \in \lbrace 1, 2, 3 \rbrace$, $u \in \lbrace 1, 3 \rbrace$ (testing both $\alpha = 1$ and primitive $u$-th roots of unity).
* **Verdict:** **CONFIRMED.**

---

## Part II: `open-questions/06-width-three.md`

### NP-06-1 — $2$-adic root valuations and Newton polygon of $N^B G(c)$ (Section "Two local restrictions")

* **Polynomial:** $N^B G(c)$ of degree $B = k + 3$ (with $N = k + 6$, $k \ge 1$ odd), where $G(c) = (F(x) - F(y))/(x - y)^3$, over $\mathbb Q_2$ with $v_2(2) = 1$.
* **Endpoints and slopes:**
  - Exact end coefficients: $N^B G(0) = 4(k+4)^{k+1}$ ($v_2 = 2$) and $N^B [c^B] G = 4^4 (k+2)^{k-1}$ ($v_2 = 8$), so the sum of all $2$-adic root valuations is $2 - 8 = -6$.
  - Direct valuation calculation from $D(t) = N t^2 - ((k+2)c + k+4)t + k c$ and $F(x) = F(y)$: for any root $c$ with $w = v_2(c) \ne 0$, the critical points satisfy $\lbrace v_2(x), v_2(y) \rbrace = \lbrace w, 0 \rbrace$, $v_2(y-1) = 1$, $v_2(x-c) = 2 + w$, and $v_2(x-1) = v_2(y-c) = \min(0, w)$. Equating $v_2(F(x)) = (k+4)w + 2\min(0,w) + 8$ and $v_2(F(y)) = 2 + 4\min(0,w)$ rules out $w > 0$ and forces $w = -6/(k+2)$ for $w < 0$.
  - Since $\sum v_2(c) = -6$, exactly $1$ root has $w = 0$ and the other $k+2$ roots have $w = -6/(k+2)$.
  - Lower Newton polygon of $N^B G(c)$ at $p = 2$: vertices $(0, 2) \to (1, 2) \to (k+3, 8)$.
    - Segment 1: length $1$, slope $0$ ($1$ unit root).
    - Segment 2: length $k+2$, slope $+6/(k+2)$ ($k+2$ roots of valuation $-6/(k+2)$).
* **Claim drawn:** Nonunit roots in any rational factor come in multiples of $b = (k+2)/\gcd(k+2, 3)$ (since $k+2$ is odd); $v_2(Y^2) \ge 4k+10$ at the unit root vs $4k+4$ at all nonunit roots; double transitivity for $k \not\equiv 1 \pmod 3$, and at most a $(q+1, 2q)$ split for $k = 3q - 2$.
* **Independent check:** Hand proof + script constructed $N^B G(c)$ directly from $F \bmod D$ and verified the exact lower Newton polygon $(0, 2) \to (1, 2) \to (k+3, 8)$ for all odd $k \in \lbrace 1, 3, 5, 7, 9, 11, 13, 15, 19 \rbrace$.
* **Verdict:** **CONFIRMED.**

### NP-06-2 — Roots off the discriminant centers at $p \mid N = k+6$ (Section "Roots off the discriminant")

* **Polynomial:** $1 - r^N + \sum_{j=1}^N \binom{N}{j} W^j = (1 + W)^N - r^N$, evaluated at $w = r/\zeta - 1$ where $r = X/Z$ and $\zeta$ is the lift of the residue of $r$ to an $m$-th root of unity in $K = \mathbb Q_p^{\mathrm{unr}}$ ($N = p^s m$, $p \nmid m$, $p \ge 5$, $k \equiv 1 \pmod 3$). Field $K(\pi)$ with $\pi^2 = N$, normalization $v(p) = 1$, value group $(1/e)\mathbb Z$ with $e \in \lbrace 1, 2 \rbrace$.
* **Endpoints and slopes:**
  - From $U(T)/T^N = 1 + N(-4z T^{-1} + (1+8c+6c^2)T^{-2} + O(\pi))$ with $c \equiv -1/2$, $X+Z \equiv -4z$, $XZ \equiv 3 \pmod\pi$, we confirm $R_1(X) - R_1(Z) \equiv (X^{-1}-Z^{-1})(-4z - \frac{3}{2}\frac{-4z}{3}) = -2z(X^{-1}-Z^{-1}) \not\equiv 0 \pmod\pi$ (since $z \not\equiv 0$ as $r \not\equiv -1$ for odd $m$, and $X \not\equiv Z$ off the discriminant). Hence $v(1 - r^N) = s$.
  - For $1 \le j \le p^s$, $v_p\binom{N}{j} = s - v_p(j)$.
  - Negative-slope lower Newton polygon: vertices $(0, s) \to (p, s-1) \to (p^2, s-2) \to \cdots \to (p^s, 0)$.
    - Segment 1: length $p$, drop $1$, slope $-1/p$.
    - Segment $i$ ($2 \le i \le s$): length $p^{i-1}(p-1)$, drop $1$, slope $-1/(p^{i-1}(p-1))$.
* **Claim drawn:** Every negative slope has denominator divisible by $p$; because $p \ge 5$ does not divide $e \in \lbrace 1, 2 \rbrace$ and $w \in K(\pi, z)$, the local degree $[K(\pi, z) : K(\pi)]$ is divisible by $p$, so roots off the discriminant centers contribute multiples of $p$ to every factor degree.
* **Independent check:** Hand proof + script verified the exact lower Newton polygon for $(p, s, m) \in \lbrace (5,1,3), (5,2,3), (5,3,1), (7,1,5), (7,2,3), (7,3,1) \rbrace$.
* **Verdict:** **CONFIRMED.**

### NP-06-3 — The two discriminant centers at $p \mid N = k+6$ and the power-of-seven step (Sections "The two discriminant centers" and "The power of seven")

* **Polynomial:** $J(z_0 + V)$ where $J(z) = \pi^B G(-1/2 + \pi z) = \mathcal H_{X,Z}(U)$, over $K(\pi)$ ($\pi^2 = N = p^s m$, $p \ge 5$, $p \nmid m$, $v(p) = 1$, value group $(1/e)\mathbb Z$ with $e \in \lbrace 1, 2 \rbrace$), centered at either simple Hensel root $z_0 \in K(\pi)$ of $\Delta(z) = (X - Z)^2 = 0$ ($\Delta \equiv 16 z^2 - 12 \pmod\pi$).
* **Endpoints and slopes:**
  - Constant term ($V^0$): at $z_0$, $X = Z = M$ is a unit ($M^2 \equiv 3 \pmod\pi$) and $U'(T) = N T^{k-1}(T-\pi)(T-\pi c)^3(T-X)(T-Z)$, so $J(z_0) = -U'''(X)/12 = -(N/6) X^{k-1}(X-\pi)(X-\pi c)^3$ has $v(J(z_0)) = s$ exactly (since $p \ge 5$).
  - Higher terms: $U(T) - T^N$ has all coefficients divisible by $N$ (valuation $\ge s$), so $J(z) \equiv \mathcal H_{X,Z}(T^N) \pmod N$ coefficientwise, where independent binomial expansion at $M \pm (X-Z)/2$ confirms the exact identity
    ```math
    \mathcal H_{X,Z}(T^N) = -\sum_{j=1}^{(N-1)/2} \frac{2j}{2^{2j}} \binom{N}{2j+1} M^{N-2j-1} \Delta^{j-1}.
    ```
  - For $1 \le j \le (p^s - 1)/2$, $v_p\big(2j \binom{N}{2j+1}\big) = s + v_p(2j) - v_p(2j+1)$. At $2j + 1 = p^i$ ($1 \le i \le s$), this gives index $h_i = j - 1 = (p^i - 3)/2$ with exact valuation $s - i$; all terms with $j < (p^i - 1)/2$ have valuation $\ge s - (i - 1)$, and all terms with $j > (p^i - 1)/2$ vanish to order $> h_i$ at $V = 0$.
  - Negative-slope lower Newton polygon at each center: vertices $(0, s) \to (h_1, s-1) \to (h_2, s-2) \to \cdots \to (h_s, 0)$ with $h_i = (p^i - 3)/2$.
    - Segment 1: length $t = (p-3)/2$, drop $1$, slope $-2/(p-3)$.
    - Segment $i$ ($2 \le i \le s$): length $l_i = p^{i-1}(p-1)/2$, drop $1$, slope $-2/(p^{i-1}(p-1))$.
    - Strictly increasing slopes since $p - 3 < p(p-1) < p^2(p-1) < \cdots$ for $p \ge 5$.
* **Claims drawn:**
  - Every later segment ($i \ge 2$) contributes multiples of $p$ to any factor degree over $K(\pi)$ (since $p \mid l_i$ and $p \nmid e$).
  - For the first segments of length $t$: if $s$ is even ($e=1$), each center contributes $0$ or $t$, so the sum is in $\lbrace 0, t, 2t \rbrace$; if $s$ is odd ($e=2$), each center contributes a multiple of $t/\gcd(t, 2)$, and the Galois involution $z \mapsto -\sigma(z)$ (extending $\sigma(\pi) = -\pi$) exchanges the two centers while preserving distances to them, so a rational factor takes the same count from both centers—yielding $0, t, 2t$ when $t$ is even (from $0+0, t/2+t/2, t+t$) and $0, 2t$ when $t$ is odd. Thus the combined first contribution always lies in $\lbrace 0, t, 2t \rbrace$, proving $D_0 \equiv 0, -3/2, -3 \pmod p$ and forcing $N = 7^s$.
  - For $N = 7^s$ ($s \ge 2$): $t = 2$, second length $7 \cdot 6 / 2 = 21$ (odd, so $\gcd(21, e) = 1$, contributing $0$ or $21$ per center), and all subsequent lengths $7^{i-1} \cdot 3$ are odd multiples of $49$. Thus $D_0 \pmod{49} \in \lbrace 2, 23, 44 \rbrace$, contradicting $D_0 = (7^s - 1)/3 \equiv 16 \pmod{49}$.
* **Independent check:** Hand proof + script computed $J(z)$ directly from $U(T) \bmod D_{\text{scaled}}(T)$ over $\mathcal O_{K(\pi)}/(p^{s+3})$, lifted $z_0$ by Newton iteration, expanded $J(z_0 + V)$, and verified exact lower convex hulls for:
  - $k = 19, N = 25 = 5^2$: vertices $(0, 2) \to (1, 1) \to (11, 0)$;
  - $k = 29, N = 35 = 5 \cdot 7$: vertices $(0, 1) \to (1, 0)$ at $p = 5$, and $(0, 1) \to (2, 0)$ at $p = 7$;
  - $k = 43, N = 49 = 7^2$: vertices $(0, 2) \to (2, 1) \to (23, 0)$ (segment lengths $2$ and $21$).
* **Verdict:** **CONFIRMED.**

### NP-06-4 — Prime order $k = p \ge 5$, cluster at $c \equiv 1 \pmod p$ (Section "Prime order and inertia at the order prime")

* **Polynomial:** $G(1 + w)$ over $K = \mathbb Q_p^{\mathrm{unr}}$ with $v_p(p) = 1$ ($k = p \ge 5$ prime, $N = p + 6$).
* **Endpoints and slopes:**
  - Modulo $p$: $D(t) \equiv 2t(3t - c - 2) \pmod p$ and $G(c) \equiv \text{const} \cdot (c-1)^6 (c+2)^{p-3} \pmod p$.
  - At $c \equiv 1$: $x \equiv 0, y \equiv 1 \pmod p$; $xy = pc/N \implies v_p(x) = 1$; $D(1) = 2(1-c)$ and $D(c) = 4c(c-1)$ give $v_p(y-1) = v_p(y-c) = v_p(1-c)$.
  - Comparing $v_p(F(x)) = p \cdot 1$ with $v_p(F(y)) = 2 v_p(1-c) + 4 v_p(1-c) = 6 v_p(1-c)$ yields $v_p(1-c) = p/6$.
  - Negative-slope lower Newton polygon of $G(1 + w)$: single segment $(0, p) \to (6, 0)$, length $6$, slope $-p/6$.
* **Claim drawn:** Because $\gcd(p, 6) = 1$ for $p \ge 5$, the denominator is $6$ over $K$, so the $6$ roots at $c \equiv 1$ form a single tame inertia $6$-cycle.
* **Independent check:** Hand proof + script computed $N^B G(1 + w)$ directly from $F \bmod D$ and verified exact negative-slope hull $(0, p) \to (6, 0)$ for $p \in \lbrace 5, 7, 11, 13 \rbrace$.
* **Verdict:** **CONFIRMED.**

### NP-06-5 — Prime order $k = p \ge 5$, cluster at $c \equiv -2 \pmod p$ (Section "Prime order and inertia at the order prime")

* **Polynomial:** $H(z_0 + u)$ where $H(z) = \pi^{-(p-3)} G(-2 + \pi z) = c^4 \Delta(z)^{t_0} + \pi^2 E(z)$ with $t_0 = (p-3)/2$, over $K(\pi)$ ($\pi^2 = p$, $\pi$-adic valuation $v_\pi(\pi) = 1$), centered at either simple Hensel lift $z_0 \in K(\pi)$ of $\Delta(z) = 0$.
* **Endpoints and slopes:**
  - Scaled discriminant: $N^2 \Delta(z) = (2z - \pi + \pi^2 z)^2 - 4(\pi^2 + 6)(-2 + \pi z) \equiv 4(z^2 + 12) \pmod\pi$, which has two distinct nonzero roots modulo $p$ for $p \ge 5$.
  - Integrality of $E(z)$: in $F(t) = t^p(t-1)^2(t-c)^4$, the $t^p$ term gives $c^4 \mathcal H_{X,Z}(T^p) \equiv c^4 \Delta^{t_0} \pmod p$ (the top term in $\mathcal H_{X,Z}(T^p)$ has coefficient $-(p-1)/2^{p-1} \equiv +1 \pmod p$); the $t^{p+1}$ coefficient $-2c^3(c+2) = -2c^3 \pi z$ combines with homogeneity $\pi^{p-2}/\pi^{p-3} = \pi$ to give $\pi^2$; all higher terms $t^{p+j}$ ($j \ge 2$) carry $\pi^j$.
  - Constant term at $z_0$: $x = y$ has $v_\pi(x) = 1$ (from $x^2 = \pi^2 c / N$), so $G(c) = -F'''(x)/12 = -N x^{p-1}(x-1)(x-c)^3/6$ has $v_\pi(G(c)) = p - 1$, whence $v_\pi(H(z_0)) = (p-1) - (p-3) = 2$, so $E(z_0)$ is a unit.
  - Translating $z = z_0 + u$: the $u^0$ term has $v_\pi = 2$, the $u^{t_0}$ term has $v_\pi = 0$ (from $c^4 \Delta(z)^{t_0}$), and all intermediate $u^j$ ($1 \le j < t_0$) come only from $\pi^2 E(z_0 + u)$, hence have $v_\pi \ge 2$.
  - Negative-slope lower Newton polygon of $H(z_0 + u)$ in $v_\pi$: single segment $(0, 2) \to (t_0, 0)$, length $t_0$, slope $-2/t_0$ (so $v_\pi(u) = 2/t_0$, and substituting $u = \pi^{2/t_0} v$ divides out $\pi^2$ to a binomial $c_1 v^{t_0} + c_0$ with $t_0$ simple nonzero roots since $p \nmid t_0$).
* **Claim drawn:** Each root near $z_0$ has degree $t_0 / \gcd(t_0, 2)$ over $K(\pi)$. Because $(c+2)^2/p = z^2 \equiv z_0^2 \ne 0 \pmod\pi$ has a square root in $K(c)$ by Hensel, $\pi \in K(c)$, so $[K(c) : K] = 2 t_0 / \gcd(t_0, 2)$, giving a single $2 t_0$-cycle if $t_0$ is odd or two $t_0$-cycles if $t_0$ is even (all tame).
* **Independent check:** Hand proof + script constructed $H(z) = \pi^{-(p-3)} N^B G(-2 + \pi z)$ directly from $F \bmod D$, lifted $z_0$ of $\Delta(z) = 0$ over $K(\pi)$ (adjoining $\sqrt{-12}$ when $-12$ is a non-residue), expanded $H(z_0 + u)$, and verified exact $\pi$-adic lower convex hull $(0, 2) \to (t_0, 0)$ for $p \in \lbrace 5, 7, 11, 13 \rbrace$.
* **Verdict:** **CONFIRMED.**
