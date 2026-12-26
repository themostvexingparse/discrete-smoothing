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

and $(n+k/2)^k C_{k,n,1}$ has a convergent expansion in powers of $(2n+k)^{-2}$ for large $n$.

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

- The second coefficient. Write $(n+k/2)^kC_{k,n,1} = E_1(k)(1 + c_1\varepsilon + c_2\varepsilon^2 + O(\varepsilon^3))$ with $\varepsilon = (2n+k)^{-2}$ and $c_1 = k\thinspace w_{k-2}/6$. The method of Section 5 extends to second order, but $\mathcal P_2 = \ddot\theta\sqrt{W(z^2)}$ is no longer entire: it is meromorphic, with a simple pole at each root $\beta$ of $W(z^2)$ of residue $-\beta^{k-3}W_1(\beta^2)^2/(8W'(\beta^2)^2)$, it vanishes to order $k$ at 0, and its polynomial part has degree at most $k + 4$. Together with the formula for $\ddot\theta'$ this gives a linear system for $W_2 = w''(0)$; we only sketch this derivation and solve the system numerically (`numerics/second_order_correction.py`): $c_2 = 0.8117424253$ ($k = 2$; this is $\pi^4/120$, the next term of Richardson's formula), $12.9022315$ for $k = 3$, $76.5326790$ for $k = 4$ and $291.949471$ for $k = 5$. A direct least-squares fit of the finite constants for $30 \le n \le 160$ gives 0.8117486, 12.902227, 76.53268, 291.94948. The linear system can be solved for any monic $W$, not only the extremal one; doing so for random $W$ and fitting with rational coefficients gives, for $k = 2, 3, 4, 5$ exactly (to 13 digits or better),

```math
c_2 = \frac{c_1^2}{2} + \frac{k}{180}\big(7\thinspace w_{k-2}^2 + 2\thinspace w_{k-3}\big) \qquad (w_{-1} = 0).
```

  We state this as a conjecture for all $k$: it is obtained numerically from a derivation that we only sketched. It predicts $c_2 = 859.632546$ for $k = 6$ and $2130.591239$ for $k = 7$, where the direct fit of the finite constants gives 859.632578 and 2130.591401 (our numerical solution of the linear system itself becomes unreliable for $k \ge 6$ and was not used there). For $k = 2$ it gives $\pi^4/120$.
- A consequence for the limit problem itself: by Theorem A (1) of 01, $E_1(k) \le (n + k/2)^kC_{k,n,1}$ for every $n$, so $\mathcal E(\varepsilon) \ge \mathcal E(0)$ for the infinitely many $\varepsilon = 1/(2n+k)^2$ accumulating at 0, hence $\mathcal E'(0) \ge 0$, that is $w_{k-2} \ge 0$: the roots of $W$ have a nonpositive sum. Numerically $w_{k-2} > 0$ for $2 \le k \le 11$ (from 2.4674 at $k = 2$ to 116.497 at $k = 11$ in steps that grow), and then $(n + k/2)^kC_{k,n,1}$ decreases to its limit for large $n$.
- The class 2 limits at even widths follow from the doubling identity $C_{2k,2m,2} = C_{k,m,1}^2$: $(2m + k)^{2k}C_{2k,2m,2} = 4^k\thinspace \mathcal E_k(1/(2m+k)^2)^2$.
- We did not find this expansion in the literature searched for 01 (Section 8 there). An additional search for asymptotic expansions of weighted Chebyshev problems found Christiansen and Rubin, *Chebyshev polynomials related to Jacobi weights* (arXiv 2409.02623), on Widom factors for Jacobi weights, building on Bernstein's papers of 1930 and 1931. They treat the norm of the monic weighted Chebyshev polynomial; our constants also involve its value at the zero of the weight, which is where the limit problem of 01 comes from. We did not read Bernstein's original papers, which may contain related results.
