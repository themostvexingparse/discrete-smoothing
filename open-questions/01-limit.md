# The limit of n^k C_{k,n,j} for every order and both classes

*26 December 2026. Written by AI systems: one wrote the text, a second one checked it in writing, and its corrections are included. Everything below is proven by hand unless it says otherwise. No step needs a computer. The numbers in Section 7 are numerical tests, not proofs.*

*Newer version: [Paper A](../papers/A/main.pdf). It has shorter proofs of several steps, and a table that says which results are proven in Lean.*

This answers the first open question of the paper (`paper/main.tex`, section "Open Questions"): the limit of n^k C_{k,n,j} exists for every order k >= 1 in both classes. In particular this settles k >= 5 in class 1, odd widths for k = 8 in class 2, and odd k in class 2. The limit is the sharp constant of an extremal problem for entire functions of exponential type, the same one for both classes. We prove that its extremal function exists, is unique, has only real zeros and equal peaks. For integer k the problem reduces to k - 1 unknown numbers, through a second-order linear differential equation, the limit of the recurrence in Corollary 2.2 of the paper. What we do *not* have is a closed formula for k >= 5. Section 6 explains how far an explicit description goes.

## 1. Notation and results

We use the paper's notation. With $p(\xi) = u(0) + 2\sum_{r=1}^n u(r)\cos(r\xi)$ and $t = \sin^2(\xi/2)$, Lemma 3.1 of the paper says

```math
C_{k,n,j} = \min_{u \in \mathcal F_{n,j}} \max_{\xi} |2\sin(\xi/2)|^k\thinspace |p(\xi)| ,
```

where the admissible $p$ are the real even trigonometric polynomials of degree at most $n$ with $p(0) = 1$, and in class 2 also $p \ge 0$. The same definition with the weight $|2\sin(\xi/2)|^a$, for a real $a > 0$, defines $C_j(a, n)$, so $C_{k,n,j} = C_j(k,n)$.

For real $a > 0$ let

- $\mathcal G_1$ be the set of even entire functions $g$ of exponential type at most 1 that are real on $\mathbb R$ and satisfy $g(0) = 1$;
- $\mathcal G_2$ be the set of those $g \in \mathcal G_1$ with $g \ge 0$ on $\mathbb R$;

```math
E_j(a) = \inf_{g \in \mathcal G_j}\ \sup_{x \in \mathbb R} |x|^a\thinspace |g(x)| .
```

These are the sharp constants of the continuous problem: for a real even distribution $u$ supported in $[-1,1]$ with $\hat u(0) = 1$, the norm of $f \mapsto (u*f)^{(k)}$ on $L^2(\mathbb R)$ is $\sup_x |x|^k|\hat u(x)|$, and by Paley-Wiener-Schwartz the possible $\hat u$ with finite norm are exactly the $g \in \mathcal G_1$ (with $\hat u \ge 0$, those in $\mathcal G_2$).

**Theorem A (the limit, with bounds for every n).** Let $a > 0$ and $j \in \lbrace 1, 2\rbrace$. Then $0 < E_j(a) < \infty$ and

```math
\lim_{n\to\infty} n^a\thinspace  C_j(a,n) = E_j(a).
```

More precisely, with $r = \lceil a/2 \rceil$:

1. $E_1(a) \le (n + a/2)^a\thinspace  C_1(a,n)$ for all $n \ge 0$ when $a$ is an integer; for all real $a$, $E_j(a) \le (n + r)^a\thinspace  C_j(a, n)$ in both classes.
2. If $a \ge 2$: $C_2(a,n) \le E_2(a)/(n+1)^a$ for all $n \ge 0$.
3. If $a \ge 2$ and $\varepsilon_n := 2\zeta(a)E_1(a)/(2\pi(n+1))^a < 1$: $C_1(a,n) \le E_1(a)/\big((n+1)^a(1-\varepsilon_n)\big)$.

**Theorem B (one function for both classes).** $E_2(a) = 2^a E_1(a/2)^2$ for every real $a > 0$.

So for every order $k$:

```math
\lim_{n\to\infty} n^k C_{k,n,1} = E_1(k), \qquad \lim_{n\to\infty} n^k C_{k,n,2} = 2^k E_1(k/2)^2 .
```

For $k = 8$ in class 2 the limit along all $n$, odd included, is $256\thinspace E_1(4)^2$, where $E_1(4) = 115.407955\ldots$ is the constant of Corollary 2.5 of the paper. For $k = 2$ in class 2, parts 1 and 2 give $C_{2,n,2} = 4/(n+1)^2$ for every $n$, the theorem of Kravitz and Steinerberger.

**Theorem C (the extremal function).** For every real $a > 0$ the infimum $E_1(a)$ is attained by exactly one function $g_a \in \mathcal G_1$. It has exponential type exactly 1, infinitely many zeros, all real and simple, $\pm x_1, \pm x_2, \ldots$ with $0 < x_1 < x_2 < \cdots$. With $x_0 = 0$, the function $x^a|g_a(x)|$ has on each interval $(x_i, x_{i+1})$ exactly one critical point $p_i$, and all these peaks have the height $E_1(a)$. If $P_n$ is the extremal polynomial of the finite problem (degree $\le n$ in $t$, $P_n(0) = 1$, weight $t^{a/2}$), then $P_n(\sin^2(x/2n)) \to g_a(x)$ uniformly on compact subsets of $\mathbb C$. The infimum $E_2(a)$ is attained by exactly one function, $g_{a/2}(x/2)^2$.

**Theorem D (integer order: k - 1 numbers).** Let $k \ge 1$ be an integer, $g = g_k$, $E = E_1(k)$, $D = kg + xg'$. There is a unique polynomial $W$ with

```math
E^2 - x^{2k} g(x)^2 = D(x)^2\thinspace  W(x^2). \tag{A}
```

$W$ is real, monic, of degree $k-1$, positive on $[0,\infty)$, and

```math
E_1(k) = k\sqrt{W(0)}, \qquad x^k g(x) = E \sin\theta(x), \qquad \theta(x) = \int_0^x \frac{u^{k-1}\thinspace du}{\sqrt{W(u^2)}} .
```

*Selection rule.* Let $W$ be any real monic polynomial of degree $k - 1$ with $W(0) > 0$ for which the function $\Phi = k\sqrt{W(0)}\thinspace \sin\theta$ (defined near 0 as above) continues to an entire function, and $g = \Phi/x^k$ has only real zeros. Then $g = g_k$, $W$ is the polynomial of (A), and $E_1(k) = k\sqrt{W(0)}$.

*The equations.* $\Phi$ continues to an entire function exactly when the roots of $W(z^2)$ are simple and, for one root $\alpha$ from each pair $\pm\alpha$, $\cos\theta(\alpha) = 0$, with $\theta$ continued along fixed disjoint arcs from 0 (proof in Section 5). These are $k - 1$ analytic equations for the $k - 1$ unknown coefficients of $W$. Equivalently, in power series: write $W = \sum_{i<k} w_i X^i$ ($w_{k-1} = 1$) and $D = \sum_j d_j X^j$ with $X = x^2$. Then (A) is equivalent to $d_0 = k$, $E^2 = k^2 w_0$, $g_j = d_j/(k+2j)$ and

```math
\sum_{i=0}^{k-1} (2s - i)\thinspace  w_i\thinspace  d_{s-i} + \frac{d_{s-k}}{2s-k} = 0 \qquad (s \ge 1;\ d_j = 0 \text{ for } j < 0,\ \text{so the last term occurs only for } s \ge k).
```

The $i = 0$ term is $2s\thinspace w_0\thinspace d_s$, so for any $w$ this recurrence determines a power series $D$; for $w_0 > 0$, $w$ is the extremal one if and only if $D$ is entire and the zeros of $g = \sum g_j x^{2j}$ are all real. (An earlier version of this note omitted the condition on the zeros. It is needed: for $k = 2$, $D$ is entire for every $w_0 = (\pi/2 + \pi l)^2$, and only $l = 0$ is extremal.) This is the $n \to \infty$ limit of the recurrence of Corollary 2.2 of the paper (under $t \approx x^2/4n^2$). In $X = x^2$, $\theta = \frac12\int_0^{x^2} X^{(k-2)/2}\thinspace dX/\sqrt{W(X)}$ lives on the curve $y^2 = W(X)$ ($k$ even) or $y^2 = X\thinspace W(X)$ ($k$ odd), of genus $\lfloor (k-1)/2 \rfloor$, the same genus as the curves of the finite problem (Proposition 2.3 of the paper): elliptic for $k = 3, 4$, genus 2 for $k = 5, 6$; see Section 6.

**Theorem E (bounds by Bessel functions).** Let $A(a) = 2^a\Gamma(a+\tfrac12)/\sqrt\pi$ and let $B(a)$ be the height of the first positive peak of $2^{a-1/2}\Gamma(a+\tfrac12)\sqrt{x}\thinspace J_{a-1/2}(x)$. Then $A(a) < E_1(a) \le B(a)$ for $a > 1$, $E_1(1) = 1$, and $B(a) \le E_1(a) \le A(a)$ for $0 < a < 1$. In particular $E_1(a)^{1/a}/a \to 2/e$.

For integer $k$, $A(k) = (2k-1)!!$, so $E_1(k) \ge (2k-1)!! = 1, 3, 15, 105, 945, \ldots$, with equality only for $k = 1$.

## 2. Proof of Theorem A

**Finiteness and positivity.** $(\sin(x/2q)/(x/2q))^{2q} \in \mathcal G_2$ with $2q \ge a$ has finite weighted supremum, so $E_j(a) < \infty$. If $g \in \mathcal G_1$ has $S = \sup|x|^a|g| < \infty$, then $g$ is bounded on $\mathbb R$; let $M = \sup_{\mathbb R}|g| \ge 1$. If $S < 1/2$, then $|g| < 1/2$ for $|x| \ge 1$, so $M$ is attained at some $x_0 \in (-1, 1)$, where $g'(x_0) = 0$. By Bernstein's inequality $|g''| \le M$ on $\mathbb R$, so by Taylor $|g(x_0 \pm 1)| \ge M/2 \ge 1/2$, and one of $x_0 \pm 1$ has modulus in $[1, 2]$: then $S \ge 1/2$. So $E_j(a) \ge 1/2$.

**Lower bounds (part 1).** Let $s(z) = \sin z / z$ (entire, even, type 1, $|s| \le 1$ on $\mathbb R$). Let $p$ be optimal for $C_1(k, n)$, $k$ an integer, and $N = n + k/2$. Put $g(z) = p(z/N)\thinspace s(z/2N)^k$. It is even, real, $g(0) = 1$, of type at most $n/N + k/(2N) = 1$, and for real $x$, with $\xi = x/N$,

```math
|x|^k |g(x)| = |p(\xi)|\thinspace |x\thinspace  s(x/2N)|^k = |p(\xi)|\thinspace |2N\sin(\xi/2)|^k \le N^k C_1(k,n).
```

For real $a$ and either class take $N = n + r$, $g(z) = p(z/N)\thinspace s(z/2N)^{2r}$, which is $\ge 0$ if $p \ge 0$; since $2r \ge a$ and $|s| \le 1$, $|x|^a|g(x)| \le |p(\xi)|\thinspace |x\thinspace s(x/2N)|^a \le N^a C_j(a, n)$.

**Upper bounds (parts 2, 3), $a \ge 2$.** Let $g \in \mathcal G_j$ with $S = \sup|x|^a|g| < \infty$, and $M = n + 1$. Then $g \in L^1 \cap L^2$. By the Paley-Wiener theorem its Fourier transform $\hat g(\tau) = \int g(x)e^{-ix\tau}dx$ vanishes almost everywhere outside $[-1,1]$; since $g \in L^1$, $\hat g$ is continuous, so it vanishes on $|\tau| \ge 1$, endpoints included. Put

```math
p(\xi) = \sum_{l \in \mathbb Z} g\big(M(\xi + 2\pi l)\big).
```

The series converges uniformly, with terms $O(l^{-2})$, so $p$ is continuous, real, even, $2\pi$-periodic, and $p \ge 0$ in class 2. Its Fourier coefficients are $\hat g(m/M)/(2\pi M)$, zero for $|m| \ge M$: $p$ is a trigonometric polynomial of degree at most $n$. Since $\sum_l (\xi + 2\pi l)^{-2} = (2\sin(\xi/2))^{-2}$ and $\sum |c_l|^{a/2} \le (\sum |c_l|)^{a/2}$ for $a \ge 2$,

```math
M^a |p(\xi)| \le S \sum_l |\xi + 2\pi l|^{-a} \le S\thinspace |2\sin(\xi/2)|^{-a}.
```

At $\xi = 0$: $p(0) = 1 + 2\sum_{l \ge 1} g(2\pi M l)$, which is $\ge 1$ in class 2 and $\ge 1 - 2S\zeta(a)/(2\pi M)^a$ in class 1. When $p(0) > 0$, $p/p(0)$ is admissible, so $C_j(a,n) \le S/(M^a p(0))$. Let $S$ decrease to $E_j(a)$.

**Upper bound for $0 < a < 2$.** Let $g \in \mathcal G_j$ with $S < \infty$ and $0 < \delta < 1$. Then $g_\delta(x) = g((1-\delta)x)\thinspace s(\delta x/2)^2 \in \mathcal G_j$, $\sup|x|^a|g_\delta| \le S/(1-\delta)^a$, and $|g_\delta(x)| \le A_\delta|x|^{-a-2}$. Periodize $g_\delta$ at scale $n$ as above ($\hat g_\delta$ vanishes outside $[-1,1]$, so the degree is at most $n$). For $|\xi| \le \pi$, using $|2\sin(\xi/2)| \le |\xi|$ and $|\xi + 2\pi l| \ge \pi|l|$ for $l \ne 0$,

```math
n^a |2\sin(\xi/2)|^a |p(\xi)| \le |n\xi|^a |g_\delta(n\xi)| + O_\delta(n^{-2}) \le S(1-\delta)^{-a} + O_\delta(n^{-2}),
```

and $p(0) = 1 + O_\delta(n^{-a-2})$. So $\limsup n^a C_j(a, n) \le S(1-\delta)^{-a}$; let $\delta \to 0$ and $S \to E_j(a)$. With part 1 this proves the limit for every $a > 0$. $\square$

## 3. Proof of Theorem B

This proof needs neither entire functions nor factorization. It uses the finite identity $C_2(a, 2m) = C_1(a/2, m)^2$, which for integer orders is the doubling identity of Gaitán-Garzón-Madrid quoted in the paper.

*Lemma 1 (finite problem).* Let $a > 0$ be real. For $n \ge 1$ the minimum of $\max_{[0,1]} t^{a/2}|P(t)|$ over real polynomials $P$ of degree $\le n$ with $P(0) = 1$ is attained. Every minimizer has $n$ simple zeros $y_1 < \cdots < y_n$ in $(0,1)$; $t^{a/2}|P|$ has exactly one critical point $t_i$ in each of $(0, y_1), \ldots, (y_{n-1}, y_n)$ and increases on $(y_n, 1]$; with $t_n = 1$, all $n + 1$ heights equal the minimum, and $(-1)^iP(t_i) > 0$.

*Proof.* Existence by compactness (as in Lemma 3.2 of the paper). If the contact set split into at most $n$ blocks of constant sign, $P - \varepsilon U$ with $U(t) = t\prod(t - c_i)$, the $c_i$ between the blocks and the sign of $U$ that of $P$ on each block, would be better for small $\varepsilon > 0$. So there are $n + 1$ alternating contacts, hence $n$ zeros in $(0,1)$. Now $(t^{a/2}P)' = \tfrac12 t^{a/2-1}(aP + 2tP')$ and $aP + 2tP'$ has degree $n$ and a zero in each of the $n$ intervals named (Rolle), so exactly one there and none elsewhere. The contacts lie in different intervals, so all heights are equal. $\square$

*Proof of Theorem B.* Let $q$ be optimal for $C_1(a/2, m)$ ($q(0) = 1$, degree $m$ in $t$). Then $q^2$ is admissible in class 2 for width $2m$, and $|2\sin(\xi/2)|^a q^2 = (|2\sin(\xi/2)|^{a/2}|q|)^2 \le C_1(a/2,m)^2$, so $C_2(a, 2m) \le C_1(a/2,m)^2$. Conversely, by Lemma 1, $q^2$ has $2m + 1$ nodes in $(0, 1]$ in increasing order, alternately peaks of $t^{a/2}q^2$ and zeros of $q$, beginning and ending with a peak. If a nonnegative $P$ of degree $\le 2m$ with $P(0) = 1$ had a smaller weighted maximum, $V = P - q^2$ would be $< 0$ at the peaks and $\ge 0$ at the zeros, with $V(0) = 0$. The Lagrange formula $V(0) = \sum_i V(x_i)w_i$ at these nodes has $(-1)^iw_i > 0$ (Lemma 4.1 of the paper), so every term is $\le 0$ and the peak terms are $< 0$: $0 < 0$. So $C_2(a, 2m) = C_1(a/2, m)^2$. Multiply by $(2m)^a$:

```math
(2m)^a C_2(a, 2m) = 2^a\big(m^{a/2} C_1(a/2, m)\big)^2 \to 2^a E_1(a/2)^2 ,
```

and by Theorem A the left side tends to $E_2(a)$. $\square$

(The first version used Akhiezer's factorization $g = f f^*$ of a nonnegative entire function of exponential type (Boas, *Entire functions*, Section 7.5); it also works, with $f$ centred to have type $1/2$, but is not needed.)

## 4. Proof of Theorem C

Fix $a > 0$, $E = E_1(a)$. For $n \ge 1$ let $P_n$ be a minimizer from Lemma 1, $p_n(\xi) = P_n(\sin^2(\xi/2))$, $g_n(x) = p_n(x/n)$, $b_n(x) = 2n\sin(x/2n)$, and $S_n = n^a C_1(a, n)$. Then $|b_n(x)|^a|g_n(x)| \le S_n$, with equality at the points $q_i^{(n)} \in (0, \pi n]$ with $\sin^2(q_i^{(n)}/2n) = t_i$, and $S_n \to E$ by Theorem A.

**Existence.** For $1 \le |x| \le \pi n$, $|b_n(x)| \ge 2|x|/\pi$, so $|g_n| \le (\pi/2)^aS_n$ there. If $\max_{\mathbb R}|g_n| =: M_n$ is attained in $(-1,1)$, Bernstein ($|g_n''| \le M_n$) and Taylor give $|g_n| \ge M_n/2$ at a point with $1 \le |x| \le 2$. So $M_n \le 2(\pi/2)^aS_n$ is bounded, and $|g_n(x+iy)| \le M_n e^{|y|}$. The $g_n$ form a normal family; let $g$ be a limit along a subsequence. It is even, real, $g(0) = 1$, of type $\le 1$, and $|x|^a|g(x)| \le E$: $g$ is extremal. Its type is exactly 1: type 0 would make $g$ constant, and type $\sigma < 1$ would make $g(x/\sigma) \in \mathcal G_1$ better.

**Zeros and peaks.** The $p_n$ have only real zeros, so by Hurwitz $g$ has only real zeros. It has infinitely many: otherwise $g = R(z)e^{bz}$ by Hadamard, $b = 0$ by evenness, and boundedness forces $g \equiv 1$. Let $0 < x_1 \le x_2 \le \cdots$ be its positive zeros with multiplicity; by Hurwitz (small disjoint discs) the $i$-th positive zero of $g_n$ tends to $x_i$. The peak $q_i^{(n)}$ lies between the $i$-th and $(i+1)$-th zero of $g_n$, so it has a limit point $p_i \in [x_i, x_{i+1}]$ with $p_i^a|g(p_i)| = E > 0$. Hence $x_i < p_i < x_{i+1}$: all zeros are simple, and $(-1)^ig(p_i) > 0$. Writing $g = \prod_j(1 - x^2/x_j^2)$, for $x > 0$

```math
\frac{x\thinspace (x^a g)'}{x^a g} = \frac{D(x)}{g(x)} = a - \sum_j \frac{2x^2}{x_j^2 - x^2}, \qquad D := a g + x g',
```

is strictly decreasing between consecutive zeros, so $x^a|g|$ has exactly one critical point in each interval, a simple zero of $D$, namely $p_i$.

**Uniqueness in class 1.** Let $f \in \mathcal G_1$ with $\sup|x|^a|f| = E$. For $0 < \delta < 1$ let $f_\delta(x) = f((1-\delta)x)\thinspace s(\delta x/2)^2$ and $Q_n(\xi) = \sum_l f_\delta(n(\xi + 2\pi l))$: an even trigonometric polynomial of degree $\le n$ with $Q_n(0) = 1 + O_\delta(n^{-a-2})$ and $Q_n(x/n) = f_\delta(x) + O_\delta(n^{-a-2})$ for $|x| \le \pi n$. In $t$, $V = Q_n - p_n$ is a polynomial of degree $\le n$. Lagrange interpolation at $t_0 < \cdots < t_n$: $V(0) = \sum_i V(t_i)w_i$ with $(-1)^iw_i > 0$, and the same for $p_n$ gives $1 = S_n\sum_i\omega_i$ with $\omega_i = |w_i|\thinspace b_n(q_i)^{-a}$. With $e_i := (-1)^iV(t_i)\thinspace b_n(q_i)^a$ we get $\sum_i e_i\omega_i = V(0) = O(n^{-a-2})$. Since $b_n(q_i) \le q_i$, $e_i \le (1-\delta)^{-a}E + O(n^{-2}) - S_n =: \eta_n \to \eta := ((1-\delta)^{-a} - 1)E$. Hence for fixed $i$ and large $n$, $e_i\omega_i \ge V(0) - \eta_n/S_n$. And $\omega_i$ is bounded below for fixed $i$: $|w_i| = \prod_{j \ne i} t_j/|t_i - t_j| \ge \prod_{j < i} t_j/(t_i - t_j)$ (the factors with $j > i$ exceed 1; the empty product is 1), which tends to $\prod_{j<i} p_j^2/(p_i^2 - p_j^2) > 0$, while $b_n(q_i) \to p_i$; so $\omega_i \ge c_i > 0$ with $c_i$ independent of $\delta$. Letting $n \to \infty$: $(-1)^i(f_\delta(p_i) - g(p_i))\thinspace p_i^a \ge -\eta/(Ec_i)$; letting $\delta \to 0$: $(-1)^if(p_i) \ge (-1)^ig(p_i) = Ep_i^{-a}$. As $|f(p_i)| \le Ep_i^{-a}$, $f(p_i) = g(p_i)$; and $p_i$ is then a maximum of $x^a|f|$ too, so $f'(p_i) = g'(p_i)$. Thus $h = f - g$ has double zeros at all $\pm p_i$. If $h \not\equiv 0$: $h$ is bounded on $\mathbb R$ and of type $\le 1$, so it is of Cartwright class, and since it is even its zero counting function satisfies $n_h(r)/r \to 2\sigma_h/\pi \le 2/\pi$ (Cartwright-Levinson theorem; Levin, *Lectures on entire functions*, Lecture 17). For $g$ (type 1) the same theorem gives $n_g(r)/r \to 2/\pi$, so by interlacing there are $\sim r/\pi$ points $p_i \le r$, and $n_h(r) \ge 4(r/\pi)(1 + o(1))$: a contradiction. So $f = g$, and since every subsequence of $(g_n)$ has a subsequence tending to an extremal function, $g_n \to g$.

**Uniqueness in class 2.** $G(x) = g_{a/2}(x/2)^2$ is extremal for $E_2(a)$ by Theorem B. Take $n = 2m$ and $p_n = q_m^2$ with $q_m$ optimal for weight $a/2$ and degree $m$; then $p_n(x/n) \to G(x)$. Use the $2m + 1$ nodes of $q_m^2$ (peaks and zeros). Let $f \in \mathcal G_2$ be extremal, $f_\delta, Q_n \ge 0$ as before, $V = Q_n - p_n$. At zero nodes $w_i < 0$ and $V = Q_n \ge 0$, so those terms are $\le 0$. At peak nodes the estimate is as in class 1. The same argument gives $f = G$ at $2p_i$ (with equal derivatives) and $f(2x_i) = 0$, hence $f'(2x_i) = 0$ since $f \ge 0$ ($p_i, x_i$ those of $g_{a/2}$). So $f - G$ has double zeros at all $\pm2p_i$ and $\pm2x_i$, a density of $4 \cdot 2 \cdot \frac{1}{2\pi} = 4/\pi > 2/\pi$, and $f = G$. $\square$

## 5. Proofs of Theorems D and E

**Existence of W.** Let $a = k$ be an integer. By Lemma 1, $S^2 - (2n)^{2k}t^kP_n^2$ (with $S = 2^k n^k\max t^{k/2}|P_n|$) is a polynomial of degree $2n + k$ in $t$ that vanishes doubly at the $n$ simple zeros $t_0, \ldots, t_{n-1}$ of $D_n = kP_n + 2tP_n'$, so it equals $D_n^2V_n$ with $\deg V_n \le k$. With $t = \sin^2(x/2n)$: $(2n)^{2k}t^kP_n^2 = b_n(x)^{2k}g_n(x)^2 \to x^{2k}g^2$ and $2tP_n'(t) = 2n\tan(x/2n)\thinspace g_n'(x) \to xg'(x)$, locally uniformly. Choose $k + 1$ distinct small $x_j > 0$ with $D(x_j) \ne 0$; then $V_n$ at the points $\tau_j = b_n(x_j)^2$ converges, the Vandermonde matrices converge to an invertible one, and so the polynomials $\tau \mapsto V_n(\tau/4n^2)$ converge coefficientwise to a polynomial $W$ of degree $\le k$, which satisfies (A). $W$ is real and unique ($D \not\equiv 0$); at $x = 0$, $E^2 = k^2W(0)$.

$W > 0$ on $[0,\infty)$: away from the $p_i$, $\Phi := x^kg$ satisfies $\Phi^2 < E^2$; at $p_i$, $D$ has a simple zero and $E^2 - \Phi^2$ a zero of order exactly 2 ($\Phi''(p_i) \ne 0$).

Degree: $\Phi' = x^{k-1}D$, so $\Phi'^2\thinspace W(x^2) = x^{2k-2}(E^2 - \Phi^2)$. On $[p_i, p_{i+1}]$, $\Phi$ runs monotonically from $\pm E$ to $\mp E$, so

```math
\pi = \int_{p_i}^{p_{i+1}} \frac{x^{k-1}\thinspace dx}{\sqrt{W(x^2)}}, \qquad \#\{i : p_i \le r\} = \frac1\pi\int_0^r \frac{x^{k-1}dx}{\sqrt{W(x^2)}} + O(1).
```

The left side is $\sim r/\pi$ (type 1 and interlacing). With $W \sim cX^q$ the integrand is $\sim c^{-1/2}x^{k-1-q}$; so $q = k - 1$ and $c = 1$. Near 0 the same equation gives $\Phi = E\sin\theta$ with $\theta$ as stated.

The recurrence: differentiating $E^2 - X^kg^2 = D^2W$ in $X$ (with $D = kg + 2Xg_X$) gives $-X^{k-1}gD = 2DD_XW + D^2W_X$; cancel $D$ and compare coefficients of $X^{s-1}$. Conversely the recurrence integrates back to (A).

**The finite system.** Let $W$ be real, monic, of degree $k-1$, $W(0) > 0$, $E = k\sqrt{W(0)}$, and $\Phi = E\sin\theta$ near 0 (positive square root at 0); $\Phi/x^k$ is even with value 1 at 0. If $\Phi$ is entire, every root $\alpha$ of $W(z^2)$ is simple: $\alpha \ne 0$, and if $u$ and $v$ are the orders of $\Phi - \Phi(\alpha)$ and of $W(z^2)$ at $\alpha$, the differential equation gives $2(u-1) + v = u$, so $u = v = 1$. If the roots are simple, choose disjoint simple arcs from 0 to them, symmetric under $z \mapsto -z$. Near $\alpha$, $\theta(z) - \theta(\alpha)$ is an odd series in $\sqrt{z - \alpha}$ with nonzero linear term, so $\sin\theta$ is regular at $\alpha$ exactly when $\cos\theta(\alpha) = 0$; the opposite root gives the same condition, because $\theta(-z) = (-1)^k\theta(z)$. Loops along these arcs around one puncture each generate the fundamental group of the punctured plane, and under these conditions each of them returns the germ of $\Phi$ to itself; so $\Phi$ is single-valued on the punctured plane and bounded near the punctures, hence entire. Conversely, if $\Phi$ is entire the conditions hold.

**Selection rule.** Let $W$ and $g = \Phi/x^k$ be as in the rule, with only real zeros, $E' = k\sqrt{W(0)}$. Let $R$ exceed the moduli of all roots of $W(z^2)$. In $|z| > R$, $z^{k-1}/\sqrt{W(z^2)}$ has a branch $1 + O(z^{-2})$, even, so without residue at infinity, with single-valued primitive $\theta(z) = z + \beta + O(1/z)$, and $\Phi = E'\cos(\theta)$ there after renaming $\beta$ ($\Phi$ is not constant and the region is connected). $\Phi$ is real on the real axis, and comparing at large integer and half-integer multiples of $\pi$ shows $\beta$ is real. Hence $\Phi$ is bounded on $\mathbb R$, $g$ has type 1, $g \in \mathcal G_1$ and has infinitely many zeros, real by assumption. They are simple: at a zero $x_i > 0$ of $g$, (A) gives $E'^2 = x_i^2g'(x_i)^2W(x_i^2)$. So, as in Section 4, $x^k|g|$ has exactly one critical point $p_i$ between consecutive zeros, $D(p_i) = 0$, and (A) gives the height $E'$ at all of them: $\sup|x|^k|g| = E' \ge E_1(k)$. Parity gives $2\beta \equiv k\pi \pmod{2\pi}$, so with $R_m = m\pi + \pi/2 - \beta$ the circles $|z| = R_m$ stay a fixed distance from the zeros of $\sin(z + \beta)$, and

```math
|D(z)| = |z|^{1-k}|\Phi'(z)| \ge c\thinspace |z|^{1-k}e^{|\mathrm{Im}\thinspace z|} \quad \text{on } |z| = R_m. \tag{H}
```

Lemma 2 below then gives $E_1(k) \ge E'$. So $E' = E_1(k)$, $g$ is extremal, and $g = g_k$ by Theorem C.

**Lemma 2 (lower bound from peaks).** Let $a > 0$, $f \in \mathcal G_1$ with $\sup|x|^a|f| < \infty$ and infinitely many zeros, all real and simple; let $p_i$ be the critical points of $x^a|f|$ as above, and assume (H) on circles $|z| = R_m \to \infty$ with $D = af + zf'$. Then no $g \in \mathcal G_1$ with $\sup|x|^a|g| < \infty$ has $|g(p_i)| < |f(p_i)|$ for all $i$. In particular $E_1(a) \ge \inf_i p_i^a|f(p_i)|$.

*Proof.* The zeros of $D$ are exactly the $\pm p_i$, all simple: with $\zeta = z^2$, $D/f = a - \sum_j 2\zeta/(x_j^2 - \zeta)$; for non-real $\zeta$ each $\mathrm{Im}(\zeta/(x_j^2 - \zeta))$ has the sign of $\mathrm{Im}\thinspace \zeta$, for $\zeta \le 0$ the value is $\ge a$, at zeros of $f$, $D = zf' \ne 0$, and on $\zeta > 0$ use the monotonicity. Suppose $g$ exists and let $h = f - g$: even, $h(0) = 0$, $h(p_i)$ has the sign of $f(p_i)$. The function $h/(zD)$ is regular at 0. At $p_i$ its residue is $h(p_i)/(p_iD'(p_i))$, and $D'(p_i) = p_i^{1-a}(x^af)''(p_i)$ has the sign opposite to $f(p_i)$; so all residues at $\pm p_i$ are negative and $\frac1{2\pi i}\oint_{|z|=R_m} h/(zD) \le 2h(p_0)/(p_0D'(p_0)) < 0$. On the other hand $|h(z)| \le C|z|^{-a}e^{|\mathrm{Im}\thinspace z|}$: in the upper half plane $u(z) = z^ah(z)e^{iz}e^{i\varepsilon z}$ is bounded on the positive imaginary axis and on both real half-lines, so by Phragmén-Lindelöf in the two quadrants it is bounded in the half plane, hence by the maximum principle bounded by its boundary bound, independent of $\varepsilon$; let $\varepsilon \to 0$; the lower half plane follows by symmetry. With (H), $|h/(zD)| = O(R_m^{-2})$ on the circles, so the integrals tend to 0: a contradiction. $\square$

**Theorem E.** $f(x) = \Gamma(\nu + 1)(2/x)^\nu J_\nu(x)$ with $\nu = a - \frac12$ lies in $\mathcal G_1$, has only real simple zeros, and $x^af = 2^\nu\Gamma(\nu+1)\thinspace y(x)$ with $y = \sqrt{x}J_\nu(x)$, which solves $y'' + q y = 0$, $q = 1 - (\nu^2 - \frac14)/x^2$. At a critical point of $y$, $y''$ has the sign opposite to $y$, so $q > 0$ there. For $\nu > \frac12$, $q$ is increasing, and $(y^2 + y'^2/q)' = -y'^2q'/q^2 \le 0$: the peak heights decrease strictly to their limit $A(a)$, by $J_\nu(x) \sim \sqrt{2/\pi x}\cos(x - \nu\pi/2 - \pi/4)$. For $-\frac12 < \nu < \frac12$ they increase strictly to $A(a)$. So $\sup|x|^a|f|$ is $B(a)$ or $A(a)$, which gives the upper bounds. Condition (H) holds by the asymptotics of $J_\nu$ on the closed right half plane and evenness of $D$, so Lemma 2 gives the lower bounds, strict for $a > 1$ since every height exceeds $A(a)$ and the extremal function attains its supremum. For $a = 1$, $f = \sin x/x$. Growth: Stirling gives $A(a)^{1/a}/a \to 2/e$, and $|J_\nu| \le 1$ ($\nu \ge 0$) with $p_0 = O(\nu)$ gives $B(a) \le A(a)\thinspace O(\sqrt a)$. $\square$

## 6. How explicit is the limit function?

- $k = 1$: $W = 1$, $\theta = x$, $g = \sin x/x$, $E_1(1) = 1$.
- $k = 2$: $W = X + w_0$ with $\theta = \sqrt{x^2 + w_0} - \sqrt{w_0}$; entireness forces $\cos\theta(\pm i\sqrt{w_0}) = \cos(-\sqrt{w_0}) = 0$, and the real-zero rule picks $\sqrt{w_0} = \pi/2$: $x^2g(x) = -\pi\cos\sqrt{x^2 + \pi^2/4}$, $E_1(2) = \pi$ (the limit of Richardson's formula, $(n+1)^2C_{2,n,1} \to \pi$).
- $k = 3$: $W = X^2 + w_1X + w_0$, $\theta$ is an elliptic integral of the first and second kind in $X$; $(E_1(3)/3)^2 = K(k_0)^4$ with $K(k_0) = 2E(k_0)$, the constant in Remark 1.8 of Gaitán-Garzón-Madrid (numerically to 30 digits).
- $k = 4$: $W$ of degree 3, $\theta = \frac12\int_0^{x^2} X\thinspace dX/\sqrt{W(X)}$, an elliptic integral; $E_1(4)$ agrees to 27 digits with the paper's Corollary 2.5.
- $k = 5$: $W$ of degree 4, $\theta = \int_0^x u^4\thinspace du/\sqrt{W(u^2)}$. In $X$: $\theta = \frac12\int_0^{x^2}X^{3/2}dX/\sqrt{W(X)}$, so the relevant curve is $y^2 = X\thinspace W(X)$, of genus 2. The limit function is $x^5g_5(x) = E\sin\theta(x)$ with four real parameters $w_0, \ldots, w_3$, fixed by the two complex conditions $\cos\theta(\alpha) = 0$ at the two pairs of roots of $W(z^2)$ (numerically $w = (44470.046, 5760.6053, 415.40682, 22.279538)$, $E_1(5) = 5\sqrt{w_0}$). $k = 6$: $\theta = \frac12\int_0^{x^2}X^2\thinspace dX/\sqrt{W(X)}$, $\deg W = 5$, genus 2 again. We have no reduction to elliptic or classical functions, and we do not expect one: the curves have genus 2 for generic $W$. As in the paper's Proposition 2.3, "no fixed-genus parametrization" is not a proof that none exists.

## 7. Numbers

All by `numerics/limit_constants.py` (the limit equations of Theorem D, Miller backward recurrence and Newton, 30 digits) and `numerics/limit_real_exponent.py` (the finite problem up to $n = 80$, extrapolated; independent of the limit equations, but the extrapolation is a guess). Neither is certified.

| $k$ | $E_1(k) = \lim n^kC_{k,n,1}$ | finite problem, extrapolated | check |
|---|---|---|---|
| 1 | 1 | | exact |
| 2 | 3.14159265358979323846 | 3.1415926535898 | $\pi$, exact |
| 3 | 16.1618155826386186442 | 16.161815582621 | $3K(k_0)^2$, 30 digits |
| 4 | 115.407955245867380506 | 115.40795524273 | paper, Corollary 2.5, 27 digits |
| 5 | 1054.39610964046738324 | 1054.3961093396 | |
| 6 | 11737.4243488321123782 | | |
| 7 | 154087.794130623367723 | | |
| 8 | 2330470.28071701545551 | | |

Class 2: $\lim n^kC_{k,n,2} = 2^kE_1(k/2)^2$: $k = 1$: 1.18675422561; $k = 2$: 4; $k = 3$: 21.4697007566; $k = 4$: $16\pi^2$; $k = 5$: 1475.32642001; $k = 6$: 16717.0741073421; $k = 7$: 222684.85266; $k = 8$: 3409663.01031222 (odd $k$ from the extrapolated finite problem with half-integer exponent, about 10 digits; even $k$ from the limit equations).

Bounds at $n = 16$, from the equal-peak values of `numerics/constants.py`. In class 1 the right column $(n + k/2)^kC$ is an **upper bound** for the limit by Theorem A.1, and $(n+1)^kC$ is a lower bound only after the factor $(1 - \varepsilon_n)$ of A.3 (for $k \ge 2$). In class 2, $(n+1)^kC$ is a **lower bound** (A.2) and $(n + \lceil k/2\rceil)^kC$ an **upper bound** (A.1).

| $k$, class | $(n+1)^kC$, $n = 16$ | limit | upper bound at $n = 16$ |
|---|---|---|---|
| 3, 1 | 14.858 | 16.1618 | 16.2083 |
| 4, 1 | 92.469 | 115.4080 | 116.2228 |
| 5, 1 | 700.34 | 1054.396 | 1068.86 |
| 6, 1 | 6161.98 | 11737.42 | 12010.14 |
| 3, 2 | 19.7126 | 21.4697 | 23.3999 |
| 5, 2 | 977.32 | 1475.33 | 1704.36 |
| 6, 2 | 8746.4 | 16717.07 | 17047.46 |
| 8, 2 | 972744 | 3409663 | 3569827 |

The extremal function rebuilt from $W$ (power series, $k = 2, \ldots, 6$) has numerically equal peaks of height $E_1(k)$ on $[0, 35]$ (relative deviation below $2\cdot10^{-6}$, the accuracy of the grid used), with one sign change between consecutive peaks; and $A(k) < E_1(k) < B(k)$ holds in all cases computed (e.g. $k = 5$: $945 < 1054.40 < 1116.78$).

## 8. Literature

Searched (by keyword in the full texts where we had them): Kravitz-Steinerberger (arXiv 2007.13700), Richardson (2310.09713; the limit for $k = 2$), Gaitán-Garzón-Madrid (2604.25074; Remarks 1.5 and 1.8 give the limits for $k = 4$ and $k = 6$ in class 2 from their closed formulas), Hindov-Nitzan-Olsen-Rydhe (2610.19010, and Hindov's thesis: the $\ell^2 \to \ell^1$ analogue, where discrete extremals converge to Landau kernels), Eremenko-Yuditskii, *Comb functions* (1109.1464; Lemma 3 represents the weighted polynomials of least deviation with weight $x^\alpha(1-x)^\beta$ through a conformal map onto a comb region, i.e. the finite problem here is of this kind), Pakovich, Ganzburg's series *Sharp constants of approximation theory* (limit relations between polynomial and entire-function constants by the same scaling idea), Revers and Lubinsky on Bernstein constants, Gorbachev's survey of Bernstein-Nikolskii constants (2609.32072), and the Hörmander-Bernhardsson problem. Web searches for "entire functions of least deviation from zero with weight", "exponential type", and for the condition $f(0) = 1$ and the weight $|x|^\alpha$ found the classical Akhiezer-Levin framework but not this problem. We did not see Akhiezer's *Lectures on approximation theory* or Levitan's papers themselves. So: we did not find Theorems A-E in the literature, but that is not proof that they are new; the method (scaling limit from polynomials to entire functions of exponential type, periodization, equioscillation) is classical, going back to Bernstein, and Ganzburg's general limit theorems may contain Theorem A as a special case.

## 9. What remains open

- A closed form for $E_1(k)$, $k \ge 5$, or a proof that none of a given kind exists.
- The rate for non-integer $a$. For integer orders in class 1 it is settled in [09-first-correction.md](09-first-correction.md): $(n + k/2)^kC_{k,n,1}$ is an analytic function of $(2n+k)^{-2}$, with the first two coefficients proven; [10-even-orders-class-two.md](10-even-orders-class-two.md) does the same for even orders in class 2.
- The guess $E_1(a) \sim c\thinspace (2a/e)^a$ with $c$ near 2 (the ratio to $2(2a/e)^a$ grows slowly: 0.68, 0.73, ..., 0.82 for $a = 1, \ldots, 10$); Theorem E only gives $E_1(a)^{1/a}/a \to 2/e$.
- For non-integer $a$ we have no finite system like Theorem D. For odd $k$ in class 2, $D^2$ does not divide $E^2 - x^kg^2$ at the negative peaks, so the proof of Theorem D does not carry over.
