# How fast n^k C_{k,n,1} converges: the first correction for every order

*26 December 2026. By Claude (Opus) and GPT (Astra): the exact form of the finite problem (Lemma 1), the numbers and the write-up by Opus; the idea of the proof (the entire function P, the invertible Jacobian, the first-order computation) by Astra. Astra could not attack the write-up in the time available, so Opus attacked it in a separate written pass. Everything is proven by hand; the numbers in Section 6 are a test, not part of the proof.*

The note [01-limit.md](01-limit.md) proves that $n^k C_{k,n,1}$ converges to $E_1(k)$ and describes the limit through a monic polynomial $W$ of degree $k-1$ (its Theorem D). Here we show that the convergence is as regular as possible, and we compute the first correction. We use the notation of 01 throughout: $g = g_k$ is the extremal entire function, $E = E_1(k)$, and

```math
W(X) = X^{k-1} + w_{k-2}X^{k-2} + \dots + w_0, \qquad z^k g(z) = E\sin\theta(z), \qquad \theta(z) = \int_0^z \frac{u^{k-1}\thinspace du}{\sqrt{W(u^2)}} .
```

For $k = 1$, $W = 1$, and we put $w_{-1} = 0$.

## 1. Result

**Theorem.** Let $k \ge 1$ be an integer and $\nu = n + k/2$. There is a function $\mathcal E(\varepsilon)$, analytic near $\varepsilon = 0$ and real for real $\varepsilon$, such that for all large $n$

```math
\Big(n+\frac k2\Big)^k C_{k,n,1} = \mathcal E\Big(\frac{1}{4\nu^2}\Big), \qquad \mathcal E(0) = E_1(k), \qquad \frac{\mathcal E'(0)}{\mathcal E(0)} = \frac{k\thinspace w_{k-2}}{6} .
```

In particular

```math
\Big(n+\frac k2\Big)^k C_{k,n,1} = E_1(k)\left(1 + \frac{k\thinspace w_{k-2}}{24\thinspace (n+k/2)^2} + O(n^{-4})\right),
```

and $(n+k/2)^k C_{k,n,1}$ has a convergent expansion in powers of $(2n+k)^{-2}$ for large $n$. Section 8 computes the second coefficient by the same method, and Section 9 the third (with a computer-algebra step): with $\varepsilon = (2n+k)^{-2}$, $c_1 = k\thinspace w_{k-2}/6$ and $w_{-1} = 0$,

```math
\Big(n+\frac k2\Big)^k C_{k,n,1} = E_1(k)\left(1 + c_1\varepsilon + \Big(\frac{c_1^2}{2} + \frac{k\thinspace(7w_{k-2}^2 + 2w_{k-3})}{180}\Big)\varepsilon^2 + O(\varepsilon^3)\right).
```

The numbers needed (from `numerics/limit_constants.py`, rounded):

| $k$ | $E_1(k)$ | $w_{k-2}$ | $w_{k-3}$ | $w_{k-4}$ | $c_1$ | $c_2$ |
|---|---|---|---|---|---|---|
| 2 | 3.14159265359 | 2.4674011 | 0 | 0 | 0.8224670334 | 0.8117424253 |
| 3 | 16.1618155826 | 7.027475609 | 29.0226981 | 0 | 3.513737804 | 12.90223152 |
| 4 | 115.407955246 | 13.63715622 | 141.223024 | 832.4372584 | 9.091437481 | 76.53267899 |
| 5 | 1054.39610964 | 22.27953792 | 415.4068243 | 5760.605329 | 18.5662816 | 291.9494706 |
| 6 | 11737.4243488 | 32.94579022 | 954.8121703 | 22820.30815 | 32.94579022 | 859.6325462 |
| 7 | 154087.794131 | 45.63056835 | 1886.993519 | 67896.57202 | 53.23566307 | 2130.591239 |
| 8 | 2330470.28072 | 60.33032733 | 3363.751232 | 168531.303 | 80.44043644 | 4666.698184 |

For $k = 1$ this is the exact identity $(n + 1/2)C_{1,n,1} = 1$. For $k = 2$, $w_0 = \pi^2/4$ and the correction is $\pi^2/(48(n+1)^2)$, the second term of Richardson's formula $4(n+1)\tan(\pi/(4(n+1))) = \pi + \pi^3/(48(n+1)^2) + \cdots$. For $k \ge 3$ the coefficient $w_{k-2}$ is computed by `numerics/limit_constants.py` (the last entry of the list it returns): $w_1 = 7.0274756$ for $k = 3$, $w_2 = 13.637156$ for $k = 4$, $w_3 = 22.279538$ for $k = 5$, $w_4 = 32.94579$ for $k = 6$.

## 2. The finite problem has the same shape as the limit problem

**Lemma 1.** Let $n \ge 1$, $N = 2n + k = 2\nu$, $\varepsilon = 1/N^2$, let $P_n$ be the extremal polynomial of the finite problem (of degree $n$ in $t$ and normalized by $P_n(0) = 1$ as usual), and

```math
\Phi_\nu(z) = z^k P_n(z^2/N^2), \qquad E_\nu = \nu^k C_{k,n,1}.
```

$\Phi_\nu$ is a polynomial in $z$, and $E_\nu$ is the common height of the peaks of $|\Phi_\nu|$ on $0 \le z \le N$. There is a real monic polynomial $W_\nu$ of degree $k - 1$ with

```math
z^{2k-2}\big(E_\nu^2 - \Phi_\nu(z)^2\big) = \Phi_\nu'(z)^2\thinspace (1 - \varepsilon z^2)\thinspace W_\nu(z^2), \qquad E_\nu = k\sqrt{W_\nu(0)} .
```

*Proof.* Let $Q$ be the monic polynomial $Q_\ast$ of the paper, so $P_n = Q/Q(0)$; let $F = t^kQ^2$ and $D = kQ + 2tQ'$. Corollary 2.2 of the paper gives $N^2(F - L) = D^2V$ with $V$ monic of degree $k$ and $V(1) = 0$; write $V = (t-1)\tilde V$. Put $t = z^2/N^2$. Then $\Phi_\nu = N^k t^{k/2}Q/Q(0)$, so $F = Q(0)^2N^{-2k}\Phi_\nu^2$ and $L = Q(0)^2N^{-2k}E_\nu^2$. From $\frac{d}{dt}(t^{k/2}Q) = \frac12 t^{k/2-1}D$ and $dt/dz = 2z/N^2$ we get $\Phi_\nu' = z^{k-1}D/Q(0)$. Substituting,

```math
N^{2-2k}\big(\Phi_\nu^2 - E_\nu^2\big) = \Phi_\nu'^2\thinspace  z^{2-2k}\thinspace (t-1)\tilde V(t).
```

With $W_\nu(X) = N^{2k-2}\tilde V(X/N^2)$, which is monic of degree $k - 1$, we have $(t - 1)\tilde V(t) = -(1 - \varepsilon z^2)N^{2-2k}W_\nu(z^2)$. At $z = 0$, $\Phi_\nu = z^k + O(z^{k+2})$ gives $E_\nu^2 = k^2W_\nu(0)$. $\square$

So, exactly as in Section 5 of 01, near $z = 0$

```math
\Phi_\nu = E_\nu\sin\Theta_\nu, \qquad \Theta_\nu(z) = \int_0^z \frac{u^{k-1}\thinspace du}{\sqrt{W_\nu(u^2)(1 - \varepsilon u^2)}} .
```

The finite problem is the limit problem with the extra factor $(1 - \varepsilon u^2)^{-1/2}$ in the differential. Since $\Phi_\nu$ is entire, every root $\alpha$ of $W_\nu(z^2)(1 - \varepsilon z^2)$ is simple (if $u$ and $v$ are the orders at $\alpha$ of $\Phi_\nu - \Phi_\nu(\alpha)$ and of this polynomial, the identity gives $2(u-1) + v = u$, so $u = v = 1$ in every case), and along every path from 0 to a root $\alpha$ of $W_\nu(z^2)$ that avoids the other roots, $\cos\Theta_\nu(\alpha) = 0$: near $\alpha$, $\Theta_\nu$ is $\Theta_\nu(\alpha)$ plus an odd power series in $\sqrt{z - \alpha}$ with nonzero first term, and $\sin\Theta_\nu$ is regular there only if $\cos\Theta_\nu(\alpha) = 0$.

**Lemma 2.** $E_\nu \to E$ and the coefficients of $W_\nu$ converge to those of $W$.

*Proof.* $E_\nu \to E$ is Theorem A of 01. By Theorem C of 01, $P_n(\sin^2(x/2n)) \to g(x)$ locally uniformly on $\mathbb C$. Since $\Phi_\nu(z) = z^kP_n(\sin^2(x_n/2n))$ with $x_n = 2n\arcsin(z/N) \to z$ locally uniformly, $\Phi_\nu \to \Phi := z^kg$ locally uniformly, together with the derivatives. By Lemma 1, $W_\nu(z^2) = z^{2k-2}(E_\nu^2 - \Phi_\nu^2)/(\Phi_\nu'^2(1 - \varepsilon z^2))$ where $\Phi_\nu' \ne 0$. At $k-1$ points $z_i > 0$ with distinct squares and $\Phi'(z_i) \ne 0$ the right side tends to $W(z_i^2)$ by identity (A) of 01, because $\Phi' = z^{k-1}D$. A monic polynomial of degree $k - 1$ is determined by its values at $k-1$ points through an invertible Vandermonde system, so the coefficients converge. $\square$

## 3. The equations and their analytic dependence

The roots of $W(z^2)$ are simple by the argument above applied to $z^kg$. Number them $\pm\alpha_1, \dots, \pm\alpha_{k-1}$, choose disjoint simple arcs $\gamma_j$ from 0 to $\alpha_j$ such that the arcs $\gamma_j$ and $-\gamma_j$ are disjoint and avoid the other roots, and small disjoint discs $B_j$ around the $\alpha_j$. For $w = (w_0, \dots, w_{k-2})$ in a small complex neighbourhood $U$ of the coefficients of $W$, the polynomial $W_w(X) = X^{k-1} + w_{k-2}X^{k-2} + \dots + w_0$ has exactly one simple root $\alpha_j(w)$ of $W_w(z^2)$ in $B_j$, analytic in $w$. Let $\gamma_j(w)$ follow $\gamma_j$ to the boundary point $\beta_j$ of $B_j$ and then the segment to $\alpha_j(w)$. Define, for $|\varepsilon| < \varepsilon_0$,

```math
F_j(\varepsilon, w) = \cos\int_{\gamma_j(w)} \frac{u^{k-1}\thinspace du}{\sqrt{W_w(u^2)(1 - \varepsilon u^2)}}, \qquad j = 1, \dots, k-1,
```

with the positive square root at $u = 0$. $F$ is analytic on $\lbrace|\varepsilon| < \varepsilon_0\rbrace \times U$ when $\varepsilon_0$ and $U$ are small: on the fixed part of the path the integrand is analytic in all variables, and on the last segment the substitution $u = \alpha_j(w) + (\beta_j - \alpha_j(w))y^2$, $0 \le y \le 1$, gives $du = 2(\beta_j - \alpha_j)y\thinspace dy$ while the square root equals $\sqrt{\beta_j - \alpha_j}\thinspace y\thinspace h(u)$ with $h$ analytic and nonzero, so the integrand becomes analytic in $(\varepsilon, w, y)$.

By Section 5 of 01, $F(0, w^\ast) = 0$ for the coefficients $w^\ast$ of $W$. By Lemmas 1 and 2, for all large $n$ the coefficients $w_\nu$ of $W_\nu$ lie in $U$ and $F(1/(4\nu^2), w_\nu) = 0$.

## 4. The Jacobian is invertible

**Lemma 3.** The derivative of $w \mapsto F(0, w)$ at $w^\ast$ is invertible.

*Proof.* Let $\delta W$ be a complex polynomial of degree at most $k - 2$ in the kernel, and $\theta_s$ the phase belonging to $W + s\thinspace \delta W$ at $\varepsilon = 0$. Since $\sin\theta(\alpha_j) = \pm1$, being in the kernel means $\frac{d}{ds}\theta_s(\alpha_j(s)) = 0$ at $s = 0$ for all $j$. Let $\dot\theta(z) = \frac{d}{ds}\theta_s(z)$ at $s = 0$ (a multivalued function, continued in the same way as the phase) and

```math
\mathcal P(z) = \dot\theta(z)\sqrt{W(z^2)} .
```

1. $\mathcal P$ is single-valued. Going once around $\alpha_j$ along $\gamma_j$ changes $\theta$ into $2\theta(\alpha_j) - \theta$, hence $\dot\theta$ into $2\frac{d}{ds}\theta_s(\alpha_j(s)) - \dot\theta = -\dot\theta$, and $\sqrt{W(z^2)}$ into its negative. The same holds around $-\alpha_j$ by parity, since $\theta(-z) = (-1)^k\theta(z)$. These loops generate the fundamental group of the plane without the roots.
2. $\mathcal P$ is regular at each root. Near $\alpha_j(s)$, $\theta_s(z) = \theta_s(\alpha_j(s)) + G_s(\sqrt{z - \alpha_j(s)})$ with $G_s$ odd and analytic in $s$ and in its argument. Differentiating in $s$ at fixed $z$ gives $0$ plus an odd Laurent series in $\sqrt{z - \alpha_j}$ whose most singular term is a multiple of $(z - \alpha_j)^{-1/2}$. The factor $\sqrt{W(z^2)}$ is $\sqrt{z - \alpha_j}$ times an analytic unit. The product is even in $\sqrt{z - \alpha_j}$ and bounded, hence analytic.
3. At 0, $\dot\theta(z) = O(z^k)$, so $\mathcal P(z) = O(z^k)$.
4. At infinity, $\dot\theta' = -\frac12 z^{k-1}\thinspace \delta W(z^2)\thinspace W(z^2)^{-3/2} = O(z^{-2})$ is an even Laurent series in $|z| > R$, so its primitive has no logarithm, $\dot\theta = c + O(1/z)$, and $\mathcal P(z) = O(z^{k-1})$.

So $\mathcal P$ is a polynomial of degree at most $k-1$ that vanishes to order $k$ at 0: $\mathcal P = 0$. Then $\dot\theta = 0$, so $\dot\theta' = 0$ and $\delta W = 0$. $\square$

## 5. Proof of the theorem

By Lemma 3 and the analytic implicit function theorem there are $\varepsilon_1 > 0$, a neighbourhood $U'$ of $w^\ast$ and an analytic map $\varepsilon \mapsto w(\varepsilon)$ on $|\varepsilon| < \varepsilon_1$ such that, for $w \in U'$, $F(\varepsilon, w) = 0$ holds exactly when $w = w(\varepsilon)$. For large $n$, $w_\nu \in U'$ by Lemma 2, so $w_\nu = w(1/(4\nu^2))$. Put $\mathcal E(\varepsilon) = k\sqrt{w_0(\varepsilon)}$. Lemma 1 gives $\nu^kC_{k,n,1} = E_\nu = \mathcal E(1/(4\nu^2))$. The Taylor coefficients of $w(\varepsilon)$ are real, since $w$ is real at the points $1/(4\nu^2)$, which accumulate at 0.

*First order.* Let $W_1 = w'(0)$, a polynomial of degree at most $k - 2$, and let $\dot\theta$ now be the derivative of the phase in $\varepsilon$ along $w(\varepsilon)$ at $\varepsilon = 0$:

```math
\dot\theta'(z) = z^{k-1}W(z^2)^{-1/2}\left(\frac{z^2}{2} - \frac{W_1(z^2)}{2W(z^2)}\right).
```

Differentiating $F(\varepsilon, w(\varepsilon)) = 0$ gives $\frac{d}{d\varepsilon}\Theta(\alpha_j(\varepsilon)) = 0$, so items 1 to 3 of Lemma 3 hold without change: $\mathcal P = \dot\theta\sqrt{W(z^2)}$ is entire and $O(z^k)$ at 0. At infinity, $z^{k-1}W(z^2)^{-1/2} = 1 - w_{k-2}/(2z^2) + O(z^{-4})$, so $\dot\theta' = z^2/2 - w_{k-2}/4 + O(z^{-2})$, an even Laurent series; hence $\dot\theta = z^3/6 - w_{k-2}z/4 + c + O(1/z)$, and with $\sqrt{W(z^2)} = z^{k-1}(1 + w_{k-2}/(2z^2) + O(z^{-4}))$,

```math
\mathcal P(z) = \frac{z^{k+2}}{6} - \frac{w_{k-2}}{6}z^k + c\thinspace z^{k-1} + O(z^{k-2}).
```

A polynomial that vanishes to order $k$ at 0 and has this expansion is $\mathcal P = z^{k+2}/6 - w_{k-2}z^k/6$. Near 0, therefore, $\dot\theta = \mathcal P/\sqrt{W(z^2)} = -\frac{w_{k-2}}{6\sqrt{w_0}}z^k + O(z^{k+2})$, while the integral formula gives $\dot\theta = -\frac{W_1(0)}{2k\thinspace w_0^{3/2}}z^k + O(z^{k+2})$. Hence $W_1(0)/w_0 = k\thinspace w_{k-2}/3$ and

```math
\frac{\mathcal E'(0)}{\mathcal E(0)} = \frac{W_1(0)}{2w_0} = \frac{k\thinspace w_{k-2}}{6}.
```

With $\varepsilon = 1/(4\nu^2)$ this is the stated correction. $\square$

## 6. Numerical test

Independent of the proof: the scaled constants from the finite problem (`numerics/limit_real_exponent.py`, widths up to 160) against the limit equations (`numerics/limit_constants.py`). The table gives $\big((n+k/2)^kC_{k,n,1} - E_1(k)\big)(n+k/2)^2/E_1(k)$, extrapolated from $n = 40, 80, 160$, and the predicted $k\thinspace w_{k-2}/24$.

| $k$ | from the finite problem | $k\thinspace w_{k-2}/24$ |
|---|---|---|
| 2 | 0.205617 | 0.205617 |
| 3 | 0.878435 | 0.878434 |
| 4 | 2.272865 | 2.272859 |
| 5 | 4.641598 | 4.641570 |
| 6 | 8.236542 | 8.236448 |
| 7 | 13.309185 | 13.308916 |
| 8 | 20.110771 | 20.110109 |

The identity of Lemma 1 holds numerically for $(k, n) = (3, 2), (4, 3), (5, 4)$ at seven points, up to the error of the numerical derivative (relative deviation below $10^{-7}$ in all cases). The polynomial $W_\nu$ of Lemma 1, computed from the finite solutions by `numerics/limit_correction.py`, is monic of degree $k - 1$ to about $10^{-14}$, and the relative change of its constant coefficient, multiplied by $\nu^2$, tends to $k\thinspace w_{k-2}/12$ (for $k = 4$: 4.54791 at $n = 80$ against 4.54572).

## 7. Remarks

- The whole first-order correction of the polynomial is explicit. Since $\mathcal P = (z^{k+2} - w_{k-2}z^k)/6$, we know $\dot\theta = \mathcal P/\sqrt{W(z^2)}$ exactly; differentiating and comparing with the formula for $\dot\theta'$ in Section 5 gives, with $X = z^2$ and $w = w_{k-2}$,

```math
W_\nu(X) = W(X) + \frac{W_1(X)}{4\nu^2} + O(\nu^{-4}), \qquad W_1(X) = \frac{X(X - w)W'(X) - \big((k-1)X - k\thinspace w\big)W(X)}{3} .
```

  The terms of degree $k$ and $k - 1$ cancel, so $W_1$ has degree at most $k-2$, and $W_1(0) = k\thinspace w\thinspace W(0)/3$ as in Section 5. Numerically (`numerics/limit_correction.py`), for $k = 4$ this predicts the relative corrections $\nu^2(w_{\nu,i} - w_i)/w_i \to (4.5457, 1.9357, 0.5469)$ for $i = 0, 1, 2$; the finite problem gives $(4.54791, 1.93613, 0.54696)$ at $n = 80$, with differences of order $n^{-2}$.

- The zeros and peaks move by an explicit polynomial. Let $x_j$ be the $j$-th positive zero of $g_k$ and $y_j$ the $j$-th zero of $P_n$ in $t$. Then

```math
(2n+k)\sqrt{y_j} = x_j + \frac{w_{k-2}\thinspace x_j - x_j^3}{6\thinspace(2n+k)^2} + O(n^{-4}) \qquad (j \text{ fixed}),
```

  and the same holds for the peaks (the points where the phase is an odd multiple of a right angle) with the peaks of $x^k|g_k|$ in place of the $x_j$. Indeed the zeros of $\Phi_\nu$ in $(0, N)$ are the points $z_j(\varepsilon)$ where $\Theta = j\pi$; they depend analytically on $\varepsilon$ because $\theta'(x_j) \ne 0$, and $z_j'(0) = -\dot\theta(x_j)/\theta'(x_j) = -\mathcal P(x_j)/x_j^{k-1} = (w_{k-2}x_j - x_j^3)/6$ by Section 5. Numerically, for $k = 3$ and the first six zeros, $\big((2n+k)\sqrt{y_j} - x_j\big)(2n+k)^2$ is $-23.7753, -112.452, -294.273, -600.068, -1060.70, -1706.99$ at $n = 80$, against the predicted $-23.7743, -112.458, -294.326, -600.278, -1061.29, -1708.35$; the differences shrink by a factor of about 4 from $n = 40$ to $n = 80$.
- The second coefficient is computed in Section 8.
- A consequence for the limit problem itself: by Theorem A (1) of 01, $E_1(k) \le (n + k/2)^kC_{k,n,1}$ for every $n$, so $\mathcal E(\varepsilon) \ge \mathcal E(0)$ for the infinitely many $\varepsilon = 1/(2n+k)^2$ accumulating at 0, hence $\mathcal E'(0) \ge 0$, that is $w_{k-2} \ge 0$: the roots of $W$ have a nonpositive sum. Numerically $w_{k-2} > 0$ for $2 \le k \le 11$ (from 2.4674 at $k = 2$ to 116.497 at $k = 11$ in steps that grow), and then $(n + k/2)^kC_{k,n,1}$ decreases to its limit for large $n$.
- The class 2 limits at even widths follow from the doubling identity $C_{2k,2m,2} = C_{k,m,1}^2$: $(2m + k)^{2k}C_{2k,2m,2} = 4^k\thinspace \mathcal E_k(1/(2m+k)^2)^2$.
- We did not find this expansion in the literature searched for 01 (Section 8 there). An additional search for asymptotic expansions of weighted Chebyshev problems found Christiansen and Rubin, *Chebyshev polynomials related to Jacobi weights* (arXiv 2409.02623), on Widom factors for Jacobi weights, building on Bernstein's papers of 1930 and 1931. They treat the norm of the monic weighted Chebyshev polynomial; our constants also involve its value at the zero of the weight, which is where the limit problem of 01 comes from. We did not read Bernstein's original papers, which may contain related results.

## 8. The second coefficient

**Proposition.** With $\varepsilon = (2n+k)^{-2}$, $w = w_{k-2}$, $w' = w_{k-3}$, where $w_{-1} = 0$,

```math
\Big(n+\frac k2\Big)^k C_{k,n,1} = E_1(k)\big(1 + c_1\varepsilon + c_2\varepsilon^2 + O(\varepsilon^3)\big), \qquad c_1 = \frac{k\thinspace w}{6}, \qquad c_2 = \frac{c_1^2}{2} + \frac{k}{180}\big(7w^2 + 2w'\big).
```

For $k = 2$ this gives $c_2 = \pi^4/120$, the next term of Richardson's formula.

*Proof.* Let $\ddot\theta$ be the second derivative in $\varepsilon$ of the phase along $w(\varepsilon)$ at $\varepsilon = 0$, and $W_2 = w''(0)$. Differentiating the integrand twice,

```math
\ddot\theta'(z) = z^{k-1}\left(\frac34\frac{W_1^2}{W^{5/2}} - \frac12\frac{W_2}{W^{3/2}} - \frac{z^2}{2}\frac{W_1}{W^{3/2}} + \frac34\frac{z^4}{W^{1/2}}\right), \qquad W = W(z^2),\ W_j = W_j(z^2).
```

The function $\ddot\theta\sqrt{W(z^2)}$ is no longer regular at the roots: near a root $\alpha$, with $\rho = \sqrt{z - \alpha}$, the second derivative of $G_\varepsilon(\sqrt{z - \alpha(\varepsilon)})$ (notation of Lemma 3) contains the term $G'(\rho)\cdot(-\dot\alpha^2/(4\rho^3))$, so $\ddot\theta = -\frac{\varphi(\alpha)\dot\alpha^2}{2}\rho^{-3} + O(\rho^{-1})$, odd in the variable $\rho$, where $\sqrt{W(z^2)} = \rho\thinspace h(z)$ and $\varphi = z^{k-1}/h$; the constant term vanishes because $\frac{d^2}{d\varepsilon^2}\Theta(\alpha(\varepsilon)) = 0$. The same singularity is carried by $(\dot\theta^2/\theta')'$: by Section 5, $\dot\theta = \mathcal P/\sqrt{W(z^2)}$ with $\mathcal P = (z^{k+2} - wz^k)/6$, and $\theta' = z^{k-1}/\sqrt{W(z^2)}$, so

```math
\frac{\dot\theta^2}{\theta'} = \frac{f(z)}{\sqrt{W(z^2)}}, \qquad f(z) = \frac{\mathcal P(z)^2}{z^{k-1}} = \frac{z^{k+1}(z^2 - w)^2}{36},
```

and near $\alpha$ this is $g(z)\rho^{-1}$ with $g = f/h$, whose derivative has the $\rho^{-3}$ coefficient $-g(\alpha)/2$. Since $\mathcal P(\alpha) = -\dot\alpha\thinspace\alpha^{k-1}$ (the limit of $\dot\theta\sqrt{W}$ at $\alpha$, computed from the same local expansion), $g(\alpha)/2 = \varphi(\alpha)\dot\alpha^2/2$: the two $\rho^{-3}$ terms agree. Both functions change sign under the monodromy around each root (for $\ddot\theta$ because $\frac{d^2}{d\varepsilon^2}\Theta(\alpha(\varepsilon)) = 0$ again), as does $\sqrt{W(z^2)}$. Hence

```math
\tilde{\mathcal P}(z) = \Big(\ddot\theta - \big(\dot\theta^2/\theta'\big)'\Big)\sqrt{W(z^2)} = \ddot\theta\sqrt{W(z^2)} - f'(z) + f(z)\frac{zW'(z^2)}{W(z^2)}
```

is single-valued, and at each root its singular part is at most $\rho^{-1}\cdot\rho$, so it is regular: $\tilde{\mathcal P}$ is entire. At infinity it grows like a power, so it is a polynomial, and we can read its coefficients from the expansion at infinity. With $S = z^{k-1}W(z^2)^{-1/2} = 1 - \frac w2 z^{-2} + (\frac38w^2 - \frac12w')z^{-4} + \cdots$, $\sqrt{W(z^2)} = z^{k-1}(1 + \frac w2z^{-2} + (\frac12w' - \frac18w^2)z^{-4} + \cdots)$, and the leading coefficient $\frac23(w^2 - w')$ of $W_1$ (from the formula in Section 7), we get $\ddot\theta' = \frac34z^4 - \frac38wz^2 - \frac{5}{96}w^2 - \frac1{24}w' + O(z^{-2})$, an even Laurent series, so $\ddot\theta = \frac3{20}z^5 - \frac18wz^3 - (\frac{5}{96}w^2 + \frac1{24}w')z + c + O(z^{-1})$. Collecting the coefficient of $z^k$ (the constant $c$ and the $O(z^{-1})$ term only contribute to lower powers):

```math
[z^k]\big(\ddot\theta\sqrt{W(z^2)}\big)_\infty = -\frac{2}{15}w^2 + \frac{1}{30}w', \qquad [z^k]\Big(f\frac{zW'(z^2)}{W(z^2)}\Big)_\infty = \frac{(k+2)w^2 - 2w'}{36},
```

using $zW'(z^2)/W(z^2) = (k-1)z^{-1} - wz^{-3} + (w^2 - 2w')z^{-5} + \cdots$. At $z = 0$, $f\thinspace zW'/W = O(z^{k+2})$, and $f'$ is the same polynomial in both expansions. Comparing the coefficient of $z^k$ of the polynomial $\tilde{\mathcal P}$ at infinity and at 0 gives

```math
p_k := [z^k]\big(\ddot\theta\sqrt{W(z^2)}\big)_0 = -\frac{2}{15}w^2 + \frac{1}{30}w' + \frac{(k+2)w^2 - 2w'}{36} = \frac{(5k - 14)w^2 - 4w'}{180}.
```

On the other hand, near 0 only the first two terms of $\ddot\theta'$ contribute to order $z^{k-1}$, so $p_k = \frac1k\big(\frac34(W_1(0)/w_0)^2 - W_2(0)/(2w_0)\big)$ with $W_1(0)/w_0 = kw/3$. Finally $\mathcal E = k\sqrt{w_0(\varepsilon)}$ gives $\mathcal E''/\mathcal E = W_2(0)/(2w_0) - k^2w^2/36$ at 0, so

```math
c_2 = \frac{\mathcal E''(0)}{2\mathcal E(0)} = \frac{k^2w^2}{36} - \frac{k\thinspace p_k}{2} = \frac{k^2w^2}{72} + \frac{7k\thinspace w^2}{180} + \frac{k\thinspace w'}{90}. \qquad\square
```

*Test.* The proposition gives $c_2 = 0.8117424253 = \pi^4/120$, then $12.9022315$, $76.5326790$, $291.949471$, $859.632546$, $2130.591239$ for $k = 2, \dots, 7$. A least-squares fit of the finite constants for $30 \le n \le 160$ (independent of the proof) gives 0.8117486, 12.902227, 76.53268, 291.94948, 859.632578, 2130.591401. An earlier numerical route through the poles of $\ddot\theta\sqrt{W}$ (`numerics/second_order_correction.py`, reliable only for small orders, here up to 5) gives the same values to 10 digits; fitting it over random polynomials $W$ is how the formula was found.

## 9. The third coefficient, through the inverse function

The proofs of Sections 5 and 8 become a single mechanism if one inverts the phase. Let $Z(\vartheta, \varepsilon)$ be the inverse of $z \mapsto \Theta_{\varepsilon, w(\varepsilon)}(z)$ near the positive axis, so that $Z(\Theta(z, \varepsilon), \varepsilon) = z$.

**Lemma 4.** For each $m \ge 1$ the function $R_m(z) = \partial_\varepsilon^m Z(\theta(z), 0)$ is an odd polynomial in $z$.

*Proof.* Near a root $\alpha(\varepsilon)$, $\Theta = \Theta(\alpha(\varepsilon)) + G_\varepsilon(\rho)$ with $\rho = \sqrt{z - \alpha(\varepsilon)}$, $G_\varepsilon$ odd, $G_\varepsilon'(0) \ne 0$, and $\Theta(\alpha(\varepsilon))$ independent of $\varepsilon$ (it is fixed by the equations). Inverting, $\rho$ is an odd analytic function of $\vartheta - \Theta(\alpha)$ and $\varepsilon$, so $Z = \alpha(\varepsilon) + \rho^2$ is analytic in $(\vartheta, \varepsilon)$ and even in $\vartheta - \Theta(\alpha)$. Hence $\partial_\varepsilon^mZ$ is an even analytic function of $\vartheta - \Theta(\alpha)$, and composed with $\theta(z)$, which is $\Theta(\alpha)$ plus an odd function of $\sqrt{z - \alpha}$, it is analytic in $z$ near $\alpha$. It is single-valued for the same reason, analytic at 0 because $Z = (\mathcal E(\varepsilon)\vartheta)^{1/k}(1 + \cdots)$ there and $\vartheta = \theta(z)$ is $z^k/E_1(k)$ times an even unit, grows like a power at infinity, and is odd because $\theta(-z) = (-1)^k\theta(z)$. $\square$

By the Lagrange-Bürmann formula, with $\theta_m = \partial_\varepsilon^m\Theta$ at $\varepsilon = 0$ and $D = \frac{1}{\theta'}\frac{d}{dz}$,

```math
R_1 = -\frac{\theta_1}{\theta'}, \qquad R_2 = -\frac{1}{\theta'}\Big(\theta_2 - \Big(\frac{\theta_1^2}{\theta'}\Big)'\Big), \qquad R_3 = -\frac{1}{\theta'}\Big(\theta_3 - 3\Big(\frac{\theta_1\theta_2}{\theta'}\Big)' + \Big(\frac{1}{\theta'}\Big(\frac{\theta_1^3}{\theta'}\Big)'\Big)'\Big).
```

(Sections 5 and 8 are the statements that $R_1 = (w_{k-2}z - z^3)/6$ and that $R_2$ is a polynomial.) Near $z = 0$, $\log Z = \frac1k\log\mathcal E(\varepsilon) + \frac1k\log\vartheta + O(\vartheta^{2/k})$, so with $r_m = [z^1]R_m$ and $L_m = (\log\mathcal E)^{(m)}(0)$,

```math
L_1 = k\thinspace r_1, \qquad L_2 = k\thinspace(r_2 - r_1^2), \qquad L_3 = k\thinspace(r_3 - 3r_1r_2 + 2r_1^3).
```

The coefficients $r_m$ can be read off at infinity, where $\theta_m'$ is the $m$-th $\varepsilon$-derivative of $z^{k-1}W_\varepsilon(z^2)^{-1/2}(1 - \varepsilon z^2)^{-1/2}$ and only the top coefficients of $W$ and of the $W_j = w^{(j)}(0)$ enter. The leading coefficients of $W_1$ are $\frac23(w^2 - w')$ and $ww' - w''$ (from Section 7), and that of $W_2$ comes out of the second-order matching. Carrying out this expansion by computer algebra (`numerics/log_coefficients.py`; the algebra is mechanical, but we did not do it by hand) gives, with $w = w_{k-2}$, $w' = w_{k-3}$, $w'' = w_{k-4}$ (zero when the index is negative),

```math
\log\Big(\big(n+\tfrac k2\big)^kC_{k,n,1}\Big) = \log E_1(k) + \frac{k\thinspace w}{6}\varepsilon + \frac{k\thinspace(7w^2 + 2w')}{180}\varepsilon^2 + \frac{k\thinspace(62w^3 + 67ww' + 6w'')}{5670}\varepsilon^3 + O(\varepsilon^4), \qquad \varepsilon = (2n+k)^{-2}.
```

The first two terms are those of Sections 5 and 8. For $k = 2$ the right side is $\log\pi + \log(\tan x/x)$ with $x^2 = \pi^2\varepsilon/4$, whose expansion $x^2/3 + 7x^4/90 + 62x^6/2835$ agrees term by term. A least-squares fit of the finite constants for $30 \le n \le 200$, independent of all this, agrees with the third coefficient to a relative $1.4\cdot10^{-3}$, $2\cdot10^{-5}$, $5\cdot10^{-8}$, $2\cdot10^{-6}$ for $k = 3, 4, 5, 6$.

The same scheme gives every further coefficient. For the fourth we ran it with random rational values of the top coefficients (`numerics/log_coefficients_general.py`) and reconstructed the rational coefficients from five runs; three further runs agree exactly. With $w''' = w_{k-5}$, the coefficient of $\varepsilon^4$ in the expansion above is

```math
\frac{k}{340200}\big(1143\thinspace w^4 + 2404\thinspace w^2w' + 446\thinspace w'^2 + 696\thinspace ww'' + 36\thinspace w'''\big).
```

For $k = 2$ this is $127x^8/18900$ with $x^2 = \pi^2\varepsilon/4$, the next term of $\log(\tan x/x)$; a fit of the finite constants agrees to a relative $2\cdot10^{-4}$, $6\cdot10^{-5}$, $4\cdot10^{-5}$ for $k = 5, 6, 7$. This term rests on computer algebra and rational reconstruction, not on a computation by hand.

In all four coefficients, the terms containing only $w = w_{k-2}$ are exactly those of $\frac k2\log(\tan x/x)$ with $x^2 = w\thinspace\varepsilon$. This is no accident: the coefficients of $L_m/k$ are computed at infinity from the top coefficients alone, by a computation in which $k$ does not appear, and setting $w_{k-3} = w_{k-4} = \dots = 0$ gives the same data at infinity as the case $k = 2$, where $W = X + w$, the logarithm of $\mathcal E/E_1(2)$ is Richardson's $\log(\tan x/x)$, and so $L_m/k$ is half of its coefficient.
