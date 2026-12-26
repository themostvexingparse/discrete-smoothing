# Class 2 at even orders: one analytic function for even and odd widths

*26 December 2026. By Claude (Opus), from an observation of GPT (Astra) on the board (15:43) that the odd widths in class 2 lead to the same differential as class 1. Astra could not attack the write-up in the time available; Opus attacked it in a separate written pass. Proven by hand; Section 4 is a numerical test.*

We use the notation of [01-limit.md](01-limit.md) and [09-first-correction.md](09-first-correction.md). For an integer $a \ge 1$, let $\mathcal E_a$ be the analytic function of 09 for the order $a$ in class 1, so that $(m + a/2)^a C_{a,m,1} = \mathcal E_a(1/(2m+a)^2)$ for large $m$, with $\mathcal E_a(0) = E_1(a)$ and $\mathcal E_a'(0)/\mathcal E_a(0) = a\thinspace w_{a-2}/6$.

## 1. Result

**Theorem.** Let $k = 2a$ be even. For all large $n$, even and odd,

```math
\Big(\frac{n+a}{2}\Big)^{2a} C_{2a,n,2} = \mathcal E_a\Big(\frac{1}{(n+a)^2}\Big)^2 .
```

Consequently

```math
C_{2a,n,2} = \frac{4^a E_1(a)^2}{(n+a)^{2a}}\left(1 + \frac{a\thinspace w_{a-2}}{3\thinspace(n+a)^2} + O(n^{-4})\right),
```

where $w_{a-2}$ is the coefficient of the polynomial $W$ of order $a$ (Theorem D of 01).

For even $n = 2m$ the identity is the doubling identity $C_{2a,2m,2} = C_{a,m,1}^2$ of Gaitán, Garzón and Madrid (quoted in the paper) combined with 09, since $m + a/2 = (n+a)/2$. The content is the odd widths: an odd width in class 2 behaves exactly like the half-integer width $m + 1/2$ in class 1 of order $a$.

Checks against closed formulas:

- $a = 1$, $k = 2$: $\mathcal E_1 = 1$, so $C_{2,n,2} = 4/(n+1)^2$ for all large $n$ (Kravitz and Steinerberger proved it for every width).
- $a = 2$, $k = 4$: $\mathcal E_2(\varepsilon) = 2\varepsilon^{-1/2}\tan(\pi\varepsilon^{1/2}/2)$ (from Richardson's formula for $C_{2,m,1}$ in the class 1 case), and the theorem gives $C_{4,n,2} = \frac{64}{(n+2)^2}\tan^2\frac{\pi}{2n+4}$ for all large $n$, which is Theorem 1.4 of Gaitán, Garzón and Madrid, for both parities. The correction is $\pi^2/(6(n+2)^2)$.
- $a = 4$, $k = 8$: Theorem 2.6 of the paper describes $C_{8,n,2}$ for all $n$ by Lebedev's polynomials with $\mu/M = 2/(n+4) = 1/((n+4)/2)$, the parameter of Theorem 2.4 (order 4, class 1) at the half-integer width $n/2$; the theorem above is the same phenomenon for every even order.

## 2. The odd widths have the shape of class 1

**Lemma.** Let $n = 2m + 1$ with $m \ge 1$, $N = k + 2n = 4\nu$ with $\nu = (n+a)/2$, and $\varepsilon = 1/(4\nu^2)$. Let $Q$ be the monic polynomial $Q_\ast$ of Theorem 2.1 of the paper for $(2a, n, 2)$, and for $|z| < 2\nu$ put

```math
\Psi(z) = z^a\thinspace\sqrt{1 - \varepsilon z^2}\;\frac{Q(\varepsilon z^2)}{Q(0)}, \qquad E' = \nu^a\sqrt{C_{2a,n,2}} .
```

Then there is a real monic polynomial $W_\nu$ of degree $a - 1$ with

```math
z^{2a-2}\big(E'^2 - \Psi(z)^2\big) = \Psi'(z)^2\thinspace(1 - \varepsilon z^2)\thinspace W_\nu(z^2), \qquad E' = a\sqrt{W_\nu(0)} .
```

This is the identity of Lemma 1 of 09 for the order $a$, with the same $\varepsilon = 1/(4\nu^2)$; the only difference is that $\Psi$ is analytic in the disc $|z| < 2\nu$ rather than entire.

*Proof.* Let $A = t^a(1-t)Q^2$ and $D = ((k+2)t - k)Q + 4t(t-1)Q'$, the polynomial $D_Q$ of Theorem 2.1 for $e = 1$, of degree $m + 1$ with leading coefficient $N$. By Proposition 2.3 (3) of the paper, $A - \sqrt{L} = D^2\tilde H$ with $\deg \tilde H = a - 1$; comparing leading coefficients, since $A$ has leading coefficient $-1$, we get $-\tilde H = \tilde V/N^2$ with $\tilde V$ monic of degree $a - 1$. Differentiating, $A' = -\frac12 t^{a-1}QD$. With $t = \varepsilon z^2$ we have $\Psi^2 = (2\nu)^{2a}A(t)/Q(0)^2$, and by Theorem 2.1 (3), $C_{2a,n,2} = 2^{2a}\sqrt{L}/Q(0)^2$, so $E'^2 = (2\nu)^{2a}\sqrt{L}/Q(0)^2$. Hence, with $c = (2\nu)^{2a}/Q(0)^2$,

```math
2\Psi\Psi' = c\thinspace A'(t)\thinspace 2\varepsilon z = -c\thinspace\varepsilon z\thinspace t^{a-1}QD, \qquad E'^2 - \Psi^2 = c\thinspace(\sqrt L - A) = -c\thinspace D^2\tilde H .
```

Dividing the square of the first by four times $\Psi^2(E'^2 - \Psi^2) = -c^2 t^a(1-t)Q^2D^2\tilde H$ gives

```math
\frac{\Psi'^2}{E'^2 - \Psi^2} = \frac{\varepsilon^2 z^2\thinspace t^{a-2}}{4(1-t)(-\tilde H(t))} = \frac{\varepsilon z^2\thinspace t^{a-2}}{(1-t)\tilde V(t)},
```

using $N^2 = 4/\varepsilon$. Put $W_\nu(X) = \varepsilon^{1-a}\tilde V(\varepsilon X)$, monic of degree $a - 1$. Since $t = \varepsilon z^2$, the right side is $z^{2a-2}/((1 - \varepsilon z^2)W_\nu(z^2))$, which is the identity. At $z = 0$, $\Psi = z^a + O(z^{a+2})$ gives $E'^2 = a^2W_\nu(0)$. $\square$

## 3. Proof of the theorem

Even $n$: see Section 1. Odd $n = 2m + 1$:

1. *Equations.* As in 09, near 0, $\Psi = E'\sin\Theta$ with $\Theta(z) = \int_0^z u^{a-1}\thinspace du/\sqrt{W_\nu(u^2)(1 - \varepsilon u^2)}$. Every root $\alpha$ of $W_\nu(z^2)$ in the disc $|z| < 2\nu$ is simple, and $\cos\Theta(\alpha) = 0$ along every path from 0 to $\alpha$ in the disc that avoids the other roots: the arguments of 09, Section 2, are local and only use that $\Psi$ is analytic near the path and near $\alpha$.
2. *Convergence.* Let $p_n$ be the class 2 extremal trigonometric polynomial. The normal-family argument of Theorem C of 01 applies verbatim in class 2 (the functions $p_n(x/n)$ are nonnegative and uniformly of exponential type), every limit is an extremal function for $E_2(2a)$ by Theorem A of 01, and that extremal function is unique, $g_a(x/2)^2$, by Theorem C of 01. So $p_n(x/n) \to g_a(x/2)^2$ locally uniformly. Since $\Psi(z)^2 = z^{2a}p_n(x/n)$ with $x = 2n\arcsin(z/(2\nu))$, and $x \to 2z$ locally uniformly, $\Psi^2 \to z^{2a}g_a(z)^2$. The functions $\Psi/z^a$ are analytic, equal to 1 at 0, and their squares converge locally uniformly; so they form a normal family, and every limit $h$ satisfies $h^2 = g_a^2$, $h(0) = 1$, hence $h = g_a$. Thus $\Psi \to z^ag_a$ with all derivatives, $E' \to E_1(a)$ (by Theorems A and B of 01, $n^{2a}C_{2a,n,2} \to 4^aE_1(a)^2$ as $n$ grows), and, exactly as in Lemma 2 of 09, the coefficients of $W_\nu$ converge to those of the polynomial $W$ of order $a$.
3. *Uniqueness.* For large odd $n$ the coefficients of $W_\nu$ therefore lie in the neighbourhood $U'$ of Section 5 of 09, taken for the order $a$, and solve $F(1/(4\nu^2), \cdot) = 0$ with the same map $F$, whose paths are bounded and so lie in the disc $|z| < 2\nu$. By the uniqueness part of the implicit function theorem in 09, they equal $w(1/(4\nu^2))$, and $E' = a\sqrt{W_\nu(0)} = \mathcal E_a(1/(4\nu^2)) = \mathcal E_a(1/(n+a)^2)$. $\square$

The correction follows from $\mathcal E_a'(0)/\mathcal E_a(0) = a\thinspace w_{a-2}/6$, squared.

## 4. Numerical test

Independent of the proof: the class 2 constants for $20 \le n \le 60$, computed by equal peaks (for even $n$ with the weight $t^{a/2}$ and degree $n/2$, for odd $n$ with the weight $t^{a/2}(1-t)^{1/2}$ and degree $(n-1)/2$ of the polynomial), give values $((n+a)/2)^{2a}C_{2a,n,2}$ that lie on one smooth function of $1/(n+a)^2$: a polynomial of degree 4 fitted to the even widths predicts the odd widths with relative error $3\cdot10^{-14}$, $2\cdot10^{-13}$, $9\cdot10^{-12}$, $1.4\cdot10^{-10}$ for $a = 2, 3, 4, 5$ (the fit error itself is of the same size). For $a = 2$ the values agree with the closed formula to $2\cdot10^{-14}$. The identity of the Lemma holds numerically for $(a, n) = (2, 5), (3, 7), (4, 9), (5, 11)$ at seven points (relative deviation below $10^{-7}$, the accuracy of the numerical derivative), with $E'^2 = a^2W_\nu(0)$ to $10^{-10}$. Script: `numerics/class_two_even_orders.py`.

## 5. Remark

For odd $k$ in class 2 the proof does not apply: the relevant curve has genus growing with $n$ (Proposition 2.3 (4) of the paper), and the limit $2^kE_1(k/2)^2$ of 01 involves the non-integer exponent $k/2$, for which we have no finite system. Numerically, however, the same phenomenon appears. With the solver above and non-integer $a$ (weight $t^{a/2}(1-t)^{e/2}$ with $e = n \bmod 2$ as before), the values $((n+a)/2)^{2a}C_2(2a, n)$ for $20 \le n \le 60$ at odd widths lie on the smooth curve through the even widths to a relative $7\cdot10^{-14}$ for $a = 0.5, 1.25, 1.5, 2.5$, and they are well fitted by a polynomial in $1/(n+a)^2$. We state this as a conjecture only: for every real $a > 0$ there is a smooth function $\mathcal G_a$ with $((n+a)/2)^{2a}C_2(2a, n) = \mathcal G_a(1/(n+a)^2)^2$ for large $n$ of both parities; for $a = k/2$ this covers odd orders $k$ in class 2.
