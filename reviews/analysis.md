# Check of notes 01, 09, 10 by an AI system

This check was made by an AI system that did not write the notes. It is not a review by a specialist. It refers to the notes at commit `ade738d`.

## 0. Method, and what it does and does not satisfy

- Each item was read as a statement first and then against its proof. For every step I checked the algebra or the logic line by line. Where I could, I re-derived a step from the statement without relying on the note's wording.
- **Honest limit on the method.** The plan asked for my own attempt at each statement before reading its proof. I did not do that for every item: for most items I read the statement and the proof in the same pass and then checked the proof. The verdicts below rest on that checking, which the plan allows ("checked every line and agree"). No entry had an own attempt written out before its proof was read; the column "Own attempt before reading the proof?" in §1 says so for each entry. My search for a counterexample to the decay bound in Lemma 2 came after I had read the proof.
- Labels: **[hand]** = checked by me on paper; **[numerical]** = my own code in `reviews/code/`; **[not checked]** = I did not verify it. "Standard" facts used without a source are named where they occur.
- **Sources.** Opened: notes 01, 09, 10 in this worktree; `paper/main.tex` (the statements of the environments at lines 149, 211, 233, 384, 418 only; I did not read `paper/main.pdf`, and I did not read the full proofs in the paper). Not opened: Kravitz–Steinerberger, Richardson, Gaitán–Garzón–Madrid, Christiansen–Rubin, Levin's *Lectures on entire functions*, Bernstein's and Akhiezer's books. Citations of those sources are therefore **not checked**.
- **Code.** `reviews/code/remez_finite.py` is my own Remez solver for the finite problem (Chebyshev basis, equioscillation exchange, 45-digit mpmath). It imports nothing from `numerics/`. The other scripts there are the drivers and fits used for the numbers in §5.

## 1. Summary of verdicts

| Item | Verdict | Label | Own attempt before reading the proof? |
|---|---|---|---|
| 01 Thm A: finiteness, positivity $E_j \ge 1/2$ | confirmed | hand | no: proof read first |
| 01 Thm A: lower bounds, part 1 ($g = p(z/N)s(z/2N)^{2r}$) | confirmed | hand | no: proof read first |
| 01 Thm A: upper bounds, parts 2, 3 ($a \ge 2$, Poisson periodization) | confirmed | hand | no: proof read first |
| 01 Thm A: upper bound for $0 < a < 2$ ($\delta$-regularization, periodization) | confirmed | hand | no: proof read first |
| 01 Thm B ($E_2(a) = 2^aE_1(a/2)^2$), incl. Lemma 1 (equioscillation) and the Lagrange sign argument | confirmed | hand | no: proof read first |
| 01 Thm C: existence, type 1, real zeros, infinitely many, simple zeros, peaks, $D/g$ monotone | confirmed | hand | no: proof read first |
| 01 Thm C / uniqueness in class 1 (Lagrange weights, $n\to\infty$ then $\delta\to0$, Cartwright count $4/\pi > 2/\pi$) | confirmed | hand | no: proof read first |
| 01 Thm C / uniqueness in class 2 | **repaired**: the step "$f(2x_i)=0$" is asserted without its argument; the argument is written out in §2.4 | hand | no: proof read first |
| 01 Thm D existence of $W$ (limit of the finite system), degree and monic, $E = k\sqrt{W(0)}$ | confirmed | hand | no: proof read first |
| 01 Thm D recurrence (coefficients) | confirmed | hand | no: proof read first |
| 01 Thm D "finite system" (simple roots, monodromy, entire) | confirmed | hand | no: proof read first |
| 01 Thm D selection rule: the form $\Phi = E'\cos\theta$, $\beta$ real, parity, (H) on circles | confirmed | hand | no: proof read first |
| 01 Lemma 2 (lower bound from peaks), the zeros of $D$, residue signs, contour argument, decay bound for $h$ | confirmed for all $a > 0$; the decay bound is proven by the Phragmén–Lindelöf argument of §2.6 (my earlier gap was withdrawn) | hand | no: proof read first; my first attempt at the decay bound, made after reading, was wrong |
| 01 Thm E (Bessel bounds), monotonicity of peak heights, asymptotics | confirmed for all $a > 0$ (lower bounds from Lemma 2) | hand | no: proof read first |
| 09 Lemma 1 (finite problem has the form of the limit problem) | algebra confirmed; the identity itself confirmed numerically for $k = 2, 3$; the input identity from the paper's Cor. 2.2 **not checked** | hand + numerical | no: proof read first |
| 09 Lemma 2 (convergence of $W_\nu$) | confirmed | hand | no: proof read first |
| 09 Section 3 (analytic dependence, substitution $u = \alpha + (\beta-\alpha)y^2$) | confirmed | hand | no: proof read first |
| 09 Lemma 3 (invertible Jacobian; single-valuedness and growth of $\mathcal P$) | confirmed | hand | no: proof read first |
| 09 Section 5 (first coefficient $\mathcal E'/\mathcal E = kw_{k-2}/6$) | confirmed | hand; numerical for $k = 2, 3, 4$ | no: proof read first |
| 09 Section 8 (second coefficient $c_2$) | the derivative formula and the combination of constants confirmed by hand; the expansions at $\infty$ not re-derived | hand + numerical ($k = 2, 3, 4$) | no: proof read first |
| 09 Section 9 (third coefficient and $\log$ form), Lemma 4 | not re-derived (the note says computer algebra); the third $\log$ coefficient confirmed numerically for $k = 3, 4$ | numerical | no: proof read first (my first read was cut off at 400 characters per line) |
| 09 Section 6 table (numerical) | agrees with my fits for $k = 2, 3, 4$ | numerical | no: proof read first |
| 10 odd-width identity (Lemma), including the square root | confirmed by hand, given the paper's Prop. 2.3(3) and Thm 2.1(3) (Prop. 2.3 statement read; Thm 2.1 not read) | hand | no: proof read first |
| 10 convergence of $\Psi$ and the implicit-function step | confirmed | hand | no: proof read first |
| 10 Theorem for $k = 2$, $k = 4$ (closed-form consequences) | the closed forms follow from 09; numerically confirmed for $a=2$, both parities, $n = 1..5$ | hand + numerical | no: proof read first |
| 10 Section 4 (numerical test) for $a = 3, 4, 5$, and the conjecture in §5 | not checked | — | — |

Honest note on independence: no entry had an own attempt written out before I read its proof. I read each statement and proof together, then checked the proof line by line, and ran numerical tests where the table says so. The "confirmed" verdicts are therefore checks of the given proofs, not independent reproofs. The brief's method was not followed for these entries.

## 2. Note 01 (limit)

### 2.1 Theorem A (limit) — confirmed

- *Finiteness and $E_j \ge 1/2$ (§2, first paragraph).* Confirmed. Detail: if $S < 1/2$ then $|g| < 1/2$ on $|x| \ge 1$ (because $|x|^a \ge 1$ there), so the sup $M \ge 1$ is attained in $(-1,1)$ and not at $\pm1$. Bernstein ($|g''| \le M$) gives $|g(x_0 \pm 1)| \ge M/2$ for the critical point $x_0$, and one of $x_0 \pm 1$ lies in $[1,2]$ in every case ($x_0 \in (0,1)$ gives $x_0+1 \in (1,2)$; $x_0 \in (-1,0)$ gives $x_0-1$; $x_0 = 0$ gives both $\pm1$). Hence $S \ge 1/2$, contradiction. [hand]
- *Part 1 (lower bounds).* Confirmed. $N = n + r$, $g(z) = p(z/N)s(z/2N)^{2r}$ has type $n/N + r/N = 1$; $|x s(x/2N)| = |2N\sin(\xi/2)|$; $|s|^{2r} \le |s|^a$ because $2r \ge a$ and $|s| \le 1$; class 2 preserved because $s^{2r} \ge 0$. [hand]
- *Part 2 ($a \ge 2$).* Confirmed. The Poisson coefficients $\hat g(m/M)/(2\pi M)$ vanish for $|m| \ge M = n+1$ (since $\hat g$ vanishes on $|\tau| \ge 1$ including endpoints, by continuity). $\sum_l |\xi+2\pi l|^{-a} \le |2\sin(\xi/2)|^{-a}$ follows from $\ell^2 \subset \ell^a$ monotonicity, equivalently from $\sum c^{a/2} \le (\sum c)^{a/2}$ with $c_l = (\xi+2\pi l)^{-2}$ and $\sum c_l = (2\sin(\xi/2))^{-2}$. $p(0) = 1 + 2\sum_{l\ge1} g(2\pi Ml)$ is correct. [hand]
- *Part 3 (class 1 with $\varepsilon_n$).* Confirmed, with $S$ in place of $E_1$ in $\varepsilon_n$ as in the proof. [hand]
- *Upper bound for $0<a<2$.* Confirmed. Checked: $g_\delta$ has type $\le 1$ (product of types $1-\delta$ and $\delta$) and is in $L^1$, so $\hat g_\delta$ is supported in $[-1,1]$ and the periodization has degree $\le n$; $|x|^a|g_\delta| \le S(1-\delta)^{-a}$; $|g_\delta| \le A_\delta|x|^{-a-2}$ (from $|s(\delta x/2)|^2 \le 4/(\delta x)^2$); the $l \ne 0$ terms are $O(n^{-2})$ after multiplying by $n^a$ because $|\xi + 2\pi l| \ge \pi|l|$ on $|\xi|\le\pi$; $p(0) = 1 + O(n^{-a-2})$; class 2 preserved since $g_\delta \ge 0$. Limit: $\limsup n^aC \le S(1-\delta)^{-a}$, then $\delta \to 0$ and inf over $g$. [hand]

### 2.2 Theorem B — confirmed

The argument is: $q$ optimal for $C_1(a/2,m)$, $q^2$ admissible of degree $2m$ in class 2, hence $C_2(a,2m) \le C_1(a/2,m)^2$; conversely, Lemma 1 gives $2m+1$ nodes (peaks and zeros of $q$, starting and ending with a peak) where $t^{a/2}q^2$ alternates between its common peak value $C^2$ and $0$. For a competitor $P \ge 0$ of degree $\le 2m$ with $P(0)=1$ and smaller weighted maximum, $V = P - q^2$ has $V(0)=0$, $V<0$ at peaks, $V \ge 0$ at zeros. The Lagrange weights at the $2m+1$ nodes satisfy $(-1)^i w_i > 0$ (I re-derived this: for $j<i$ the factor $-x_j/(x_i-x_j)$ is negative; for $j > i$ it is positive). So $0 = V(0) = \sum V(x_i)w_i < 0$ — the peak terms are strictly negative and the zero terms are $\le 0$ — a contradiction. [hand]

Finally $(2m)^aC_2(a,2m) = 2^a(m^{a/2}C_1(a/2,m))^2 \to 2^aE_1(a/2)^2$ by Theorem A applied at weight $a/2$, and this limit equals $E_2(a)$ by Theorem A. No circularity: Theorem A's proof does not use Theorem B. [hand]

Lemma 1 (equioscillation, §3) — confirmed. The Rolle count is right: $aP+2tP'$ has degree $n$ and one zero in each of the $n$ intervals $(0,y_1),\dots,(y_{n-1},y_n)$ (the first from $t^{a/2}P$ vanishing at $0$), so none in $(y_n,1]$. The perturbation $P - \varepsilon U$ with $U = t\prod(t-c_i)$ keeps $P(0)=1$ because $U(0)=0$; this is the standard alternation argument and I checked its sign bookkeeping. [hand]

### 2.3 Theorem C and uniqueness in class 1 — confirmed (one presentation point)

- *Existence, boundedness, type 1, nonzero type.* Confirmed. Note the case "maximum attained at $|x| \ge 1$" is immediate from $|g_n| \le (\pi/2)^aS_n$ there and is not written out; the periodicity of $p_n$ covers $|x| > \pi n$. Type exactly 1: type 0 forces $g \equiv 1$, contradicting $|x|^a|g|$ bounded; type $\sigma<1$ gives $\sup|x|^a|g(x/\sigma)| = \sigma^aE < E_1(a)$, contradiction. [hand]
- *Infinitely many zeros.* Confirmed via Hadamard and evenness ($b = 0$), then $g$ bounded polynomial, so constant, contradicting $\sup|x|^a|g|<\infty$. [hand]
- *Peaks.* Confirmed: the $i$-th positive zero of $g_n$ tends to $x_i$ (Hurwitz); the peak $q_i^{(n)}$ between the $i$-th and $(i+1)$-th zeros has limit $p_i \in [x_i,x_{i+1}]$ with $p_i^a|g(p_i)| = E>0$, so the interval is strict, zeros are simple, and $(-1)^ig(p_i)>0$. The index convention should be stated: $x_0 = 0$ and $p_0 \in (0, x_1)$, consistent with the Lemma 1 peaks $t_0 \in (0,y_1)$. [hand]
- *Product and $D/g$.* Confirmed. $x(x^ag)'/(x^ag) = D/g = a - \sum_j 2x^2/(x_j^2-x^2)$ (checked by differentiating the product). Each term is decreasing between consecutive zeros, from $+\infty$ to $-\infty$, so exactly one critical point per interval. The product form needs $\sum 1/x_j^2 < \infty$, which holds since the zero counting function is $O(r)$; the note does not spell this out. [hand]
- *Uniqueness in class 1.* Confirmed step by step. I checked: the Lagrange weights $w_i$ for $t_0 < \dots < t_n$ with $(-1)^iw_i>0$; $1 = S_n\sum\omega_i$ from $p_n$; $e_i\omega_i = V(t_i)w_i$ with $e_i := (-1)^iV(t_i)b_n(q_i)^a$; the inequality $e_i \le \eta_n$ from $b_n(q_i) \le q_i$ and $|f_\delta(x)||x|^a \le (1-\delta)^{-a}E$ up to $O(n^{-a-2})$; $\sum_{j\ne i}\omega_j \le 1/S_n$ and $\eta_n > 0$ for large $n$, which give $e_i\omega_i \ge V(0) - \eta_n/S_n$; the lower bound $\omega_i \ge c_i > 0$ with $c_i$ independent of $\delta$ (the limit of $|w_i|$ is $\prod_{j<i}p_j^2/(p_i^2-p_j^2)$ times factors $\ge 1$, and $p_j < p_i$ by the strictness in the peaks part); the passage $n\to\infty$, then $\delta\to0$; $f(p_i)=g(p_i)$ and $f'(p_i)=g'(p_i)$; the double zeros of $h = f-g$ at $\pm p_i$ (evenness); Cartwright–Levinson for the bounded type-$\le1$ function $h$ (standard fact, I did not check Levin's text) gives $n_h(r)/r \to 2\sigma_h/\pi \le 2/\pi$, while $\ge 4r/\pi(1+o(1))$ zeros are forced: contradiction. [hand; the Cartwright step is a standard fact, not checked against the source]

### 2.4 Uniqueness in class 2 — repaired (one missing step)

The note asserts "the same argument gives $f = G$ at $2p_i$ (with equal derivatives) and $f(2x_i)=0$". The first claim follows from the peak estimate as in class 1. The second is **not** explained. Repair, written out:

Let $n = 2m$, $p_n = q_m^2$, $V = Q_n - p_n$ with $Q_n \ge 0$. Lagrange at the $2m+1$ nodes of $q_m^2$ (peaks at even indices, zeros at odd indices): $V(0) = \sum_{\text{peaks}} V(x_i)w_i + \sum_{\text{zeros}} V(x_i)w_i$. At a zero node $V(x_i) = Q_n(x_i) \ge 0$ and $w_i < 0$. Hence
$$\sum_{\text{zeros}} |w_i|\,Q_n(x_i) = \sum_{\text{peaks}} V(x_i)w_i - V(0) \le \sum_{\text{peaks}} e_i\omega_i + |V(0)| \le \eta_n\sum_{\text{peaks}}\omega_i + |V(0)| \le \eta_n/S_n + O(n^{-a-2}),$$
using $e_i \le \eta_n$ and $\omega_i > 0$ as in §2.3. As $n \to \infty$, $\eta_n/S_n \to \eta/E = ((1-\delta)^{-a}-1)$, and $|w_i|$ is bounded below for each fixed zero node. Here $|w_i| \ge c_i > 0$ for each zero node, with $c_i$ independent of $\delta$ (the same product bound as in §2.3). Hence $\limsup_n Q_n(x_i) \le ((1-\delta)^{-a}-1)/c_i$. Since $Q_n(x_i) \to f_\delta(2x_i)$, letting $n\to\infty$ and then $\delta\to0$ gives $f(2x_i) = 0$. Since $f \ge 0$, $f'(2x_i) = 0$. This is the missing step. [hand]

The rest of the class 2 argument is correct: the count of zeros of $f - G$ (double zeros at $\pm 2p_i$ and $\pm 2x_i$, since $G = g_{a/2}(x/2)^2$ has double zeros) gives density $4/\pi > 2/\pi$, contradicting Cartwright–Levinson as before. [hand]

### 2.5 Theorem D — existence, recurrence, finite system: confirmed; selection rule: see 2.6

- *Existence of $W$ (§5, "Existence of W").* Checked: $D_n = kP_n + 2tP_n'$ has its $n$ roots at the interior peaks $t_0,\dots,t_{n-1}$ (not at $0$ or $1$), $(t^{k/2}P_n)' = \frac12t^{k/2-1}D_n$, so $F = (2n)^{2k}(M_n^2 - t^kP_n^2)$ is a polynomial of degree $2n+k$ with double zeros at those roots, and $F = D_n^2V_n$ with $\deg V_n \le k$. The identities $(2n)^{2k}t^k = b_n^{2k}/1$ and $2tP_n'(t) = 2n\tan(x/2n)g_n'(x)$ are correct (I re-derived the second from $dt/dx = \sin(x/n)/(2n)$). [hand]
- *Degree and leading coefficient.* Confirmed: $\int_{p_i}^{p_{i+1}} x^{k-1}\,dx/\sqrt{W(x^2)} = \pi$ from $\Phi' = x^{k-1}D$ and $\Phi'^2W = x^{2k-2}(E^2-\Phi^2)$, and the counting $\#\{p_i \le r\} \sim r/\pi$ forces $\deg W = k-1$, monic. [hand]
- *Positivity of $W$ on $[0,\infty)$.* Confirmed. Note that it follows from the real-zeros argument of §2.6 that $|\Phi| \le E$ on $\mathbb R$, not from a hypothesis. [hand]
- *Recurrence.* Confirmed. I re-derived it: differentiating $E^2 - X^kG^2 = D^2W$ in $X$ gives $-X^{k-1}GD = 2DD_XW + D^2W_X$; cancelling $D$ and comparing the coefficient of $X^{s-1}$ gives $\sum_i (2s-i)w_id_{s-i} = -d_{s-k}/(2s-k)$. The $i=0$ term $2sw_0d_s$ is right and the denominator $2s-k \ge k$ when $s \ge k$. [hand]
- *Finite system and single-valuedness.* Confirmed. Simplicity of roots: the order count $2(u-1)+v = u$ holds with $c = \Phi(\alpha) = \pm E$, which is forced by (A) at $\alpha$ (since $E^2 - \Phi(\alpha)^2 = D(\alpha)^2 W(\alpha^2) = 0$); the note does not say this, but it follows from (A). Monodromy: a loop around a simple root sends $\theta \mapsto 2\theta(\alpha)-\theta$, and $\sin$ is invariant iff $\cos\theta(\alpha) = 0$, also for $-\alpha$ since $\theta(-z) = (-1)^k\theta(z)$. [hand]

### 2.6 Lemma 2 and the selection rule — confirmed for all $a > 0$ (earlier gap withdrawn)

**What is confirmed.**

- Zeros of $D$: exactly $\pm p_i$, all simple. The identity $\operatorname{Im}(\zeta/(x_j^2-\zeta))$ has the sign of $\operatorname{Im}\zeta$ is correct, so $D/f \ne 0$ for non-real $\zeta = z^2$; $D/f \ge a$ for $\zeta < 0$; zeros on $\zeta > 0$ are the critical points. [hand]
- Residues: $D'(p_i) = p_i^{1-a}(x^af)''(p_i)$ (checked) has the sign opposite to $f(p_i)$; $h(p_i)$ has the sign of $f(p_i)$ if $|g(p_i)| < |f(p_i)|$; residues at $\pm p_i$ are equal (the function $h/(zD)$ is odd) and negative. [hand]
- Regularity of $h/(zD)$ at $0$ ($h(0)=0$, $D(0)=af(0)\ne0$). [hand]
- (H) in the selection rule ($|D(z)| \ge c|z|^{1-k}e^{|\operatorname{Im}z|}$ on $|z| = R_m$) follows from $\Phi = E'\cos\theta$ with $\theta = z+\beta+O(1/z)$, via $\Phi' = z^{k-1}D$ and $|\sin w| \ge c e^{|\operatorname{Im}w|}$ away from the zeros; the circles $|z| = R_m = (m+\frac12)\pi - \beta$ keep distance $\pi/2$ from the real zeros. [hand]
- $\beta$ real and $2\beta \equiv k\pi \pmod{2\pi}$, from $\Phi$ real and from the parity $\theta(-z) = 2\beta-\theta(z)$ (since $\theta'$ is even). [hand]

**Earlier gap: withdrawn.** I had written that the decay bound $|h(z)| \le C|z|^{-a}e^{|\operatorname{Im}z|}$ was unproven for $a \ge 2$. The argument below proves it for every $a > 0$, so the gap was my error. Written out in full, with $C := \sup_{\mathbb R}|x|^a|h(x)|$ and $M := \sup_{\mathbb R}|h| < \infty$ (finite because $f,g \in \mathcal G_1$ are bounded, as in §2.1):

- *Setup.* For fixed $\varepsilon > 0$ let $u_\varepsilon(z) = z^a h(z)e^{iz}e^{i\varepsilon z}$ on the closed upper half-plane (principal branch; continuous up to the real axis since $a > 0$, analytic inside). Note $|e^{iz}e^{i\varepsilon z}| = e^{-(1+\varepsilon)\operatorname{Im}z} \le 1$ there.
- *Boundary.* On $\mathbb R$: $|u_\varepsilon(x)| = |x|^a|h(x)| \le C$, independent of $\varepsilon$.
- *Qualitative boundedness (any $\varepsilon$).* On $i\mathbb R_+$: $|u_\varepsilon(iy)| \le My^ae^{-\varepsilon y} \le K_\varepsilon$. In each quadrant $|u_\varepsilon| \le M|z|^a$, of order $1 < 2$, so Phragmén–Lindelöf in the quadrant gives $|u_\varepsilon| \le \max(C, K_\varepsilon)$ there. Hence $u_\varepsilon$ is bounded on the half-plane. Only this qualitative bound uses $K_\varepsilon$; it never enters the final constant.
- *Quantitative bound.* For a bounded holomorphic $u$ on the open half-plane, continuous to the boundary, with $|u| \le C$ on $\mathbb R$: put $v_\delta(z) = u(z)/(1 - i\delta z)$. For $z$ in the half-plane, $\operatorname{Re}(1 - i\delta z) = 1 + \delta\operatorname{Im}z \ge 1$, so $1 - i\delta z \ne 0$ and $|v_\delta| \le C$ on $\mathbb R$ (there $|1-i\delta x| \ge 1$). Also $v_\delta \to 0$ at infinity because $u$ is bounded. The maximum principle on large half-discs gives $|v_\delta| \le C$ on the half-plane, so $|u(z)| \le C|1-i\delta z| \to C$ as $\delta\to0$. Thus $|u_\varepsilon(z)| \le C$ for all $\varepsilon > 0$.
- *Conclusion.* $|z|^a|h(z)|e^{-(1+\varepsilon)\operatorname{Im}z} \le C$ on the upper half-plane; let $\varepsilon\to0$: $|h(z)| \le C|z|^{-a}e^{\operatorname{Im}z}$. The lower half-plane follows from $h(\bar z) = \overline{h(z)}$. [hand]

Consequently, on $|z| = R_m$, with (H) in the form $|D(z)| \ge c|z|^{1-a}e^{|\operatorname{Im}z|}$ (which is what the selection-rule argument gives for general $a$; see the presentation point below),
$$\Big|\frac{h(z)}{zD(z)}\Big| \le \frac{C|z|^{-a}e^{|\operatorname{Im}z|}}{|z|\cdot c|z|^{1-a}e^{|\operatorname{Im}z|}} = \frac{C}{c}|z|^{-2} \to 0 \quad\text{for every } a > 0.$$
The contour integral tends to $0$, which contradicts the negative sum of residues $\le 2\operatorname{res}_{p_0} < 0$. So Lemma 2 holds for every $a > 0$, and I withdraw the restriction $0 < a < 2$. [hand]

**What this changes.** None of the verdicts that depended on the gap is a gap now:

1. The selection rule of Theorem D holds for all $k \ge 1$.
2. The lower bounds of Theorem E hold for all $a > 0$, including the lower half of $E_1(a)^{1/a}/a \to 2/e$, and the strictness $A(a) < E_1(a)$ for $a > 1$.
3. Theorems A, B, C, the class-1 and class-2 uniqueness, Theorem D existence and recurrence, note 09 and note 10 were never affected.

For the selection rule the order is $a = k$ (an integer), and (H) is exactly the hypothesis $|D| \ge c|z|^{1-k}e^{|\operatorname{Im}z|}$ derived there. No further work is needed.

**Presentation points (not errors).** Lemma 2's statement says "assume (H)" but (H) is only written in the selection rule (with $k$); it should be stated for general $a$ with $|D| \ge c|z|^{1-a}e^{|\operatorname{Im}z|}$. The bound "$p_0 = O(\nu)$" and "$|J_\nu| \le 1$" in the growth paragraph of Theorem E are used without proof (I did not re-derive them); the conclusion $B(a)\le A(a)O(\sqrt a)$ is plausible.

### 2.7 Theorem E — confirmed for all $a > 0$ (see 2.6)

- The Bessel function $f = \Gamma(\nu+1)(2/x)^\nu J_\nu$ with $\nu = a - \frac12$ is in $\mathcal G_1$, $x^af = 2^\nu\Gamma(\nu+1)\,y$ with $y = \sqrt x J_\nu$; $y'' + qy = 0$ with $q = 1 - (\nu^2-\frac14)/x^2$. [hand]
- At a critical point of $y$, $yy'' \le 0$, so $q \ge 0$ there. [hand]
- $(y^2+y'^2/q)' = -y'^2q'/q^2$: for $\nu > \frac12$, $q' > 0$ so the peak heights decrease to $A(a)$; for $|\nu| < \frac12$, $q' < 0$ so they increase to $A(a)$. I re-checked the sign of $q'$ in both regimes. [hand]
- Limit $A(a) = 2^a\Gamma(a+\frac12)/\sqrt\pi$ from $J_\nu(x)\sim\sqrt{2/(\pi x)}\cos(\cdot)$. [hand]
- Upper bounds $E_1 \le B$ ($a>1$) and $E_1 \le A$ ($0<a<1$) follow from the sup of these Bessel functions. [hand]
- Lower bounds via Lemma 2 for all $a > 0$. [hand, given 2.6]
- Stirling: $A(a)^{1/a}/a \to 2/e$. [hand]
- Sanity check against the other numbers: for $a=2$, $B(2) \approx 3.19$ (first peak of $3|\sin x - x\cos x|/x$), and $A(2) = 3 < \pi = E_1(2) \le B(2)$, consistent with the closed form in §5. [hand, rough]

## 3. Note 09 (first correction)

- **Lemma 1 (finite problem has the form of the limit problem).** The algebra from $N^2(F-L) = D^2V$ (taken as the paper's Corollary 2.2 input) to the identity $z^{2k-2}(E^2-\Phi^2) = \Phi'^2(1-\varepsilon z^2)W_\nu(z^2)$ is correct. I re-derived it: $\Phi' = z^{k-1}D/Q(0)$; $V = (t-1)\tilde V$; $W_\nu(X) = N^{2k-2}\tilde V(X/N^2)$ is monic of degree $k-1$; $E^2 = k^2W_\nu(0)$ from $\Phi = z^k + O(z^{k+2})$. [hand]
  The identity itself I checked numerically: $z^{2k-2}(E^2-\Phi^2)/(\Phi'^2(1-\varepsilon z^2))$ is a monic polynomial in $z^2$ of degree $k-1$ with $E = k\sqrt{W(0)}$, residual $5.6\cdot10^{-37}$ for $(k,n) = (2,4)$ and $3.5\cdot10^{-31}$ for $(3,5)$ (`reviews/code/lemma1_check.py`). [numerical]
  Not checked: that the paper's Corollary 2.2 contains the identity $N^2(F-L) = D^2V$ with $V$ monic of degree $k$ and $V(1)=0$ (the paper's `cor:recurrence` is a recurrence; I did not read its proof).
- **Lemma 2 (convergence of $W_\nu$).** Confirmed. $\Phi_\nu\to z^kg$ locally uniformly with derivatives; $W_\nu(z_i^2)\to W(z_i^2)$ at $k-1$ points with distinct squares and $\Phi'(z_i) \ne 0$; Vandermonde. [hand]
- **Section 3 (analytic dependence).** Confirmed. The substitution $u = \alpha+(\beta-\alpha)y^2$ turns $1/\sqrt{u-\alpha}$ into an analytic function of $y$ times $dy$; the other factors are nonvanishing and analytic. [hand]
- **Lemma 3 (Jacobian).** Confirmed. (i) Kernel means $\frac{d}{ds}\Theta_j = 0$ because $\sin\Theta_j = \pm1$ at $s=0$. (ii) $\mathcal P = \dot\theta\sqrt{W(z^2)}$ is single-valued (the sign flips cancel). (iii) regular at roots. (iv) $\dot\theta' = O(z^{-2})$ is even, so $\dot\theta = c + O(1/z)$ and $\mathcal P = O(z^{k-1})$. Then $\mathcal P$ is a polynomial of degree $\le k-1$ vanishing to order $k$ at $0$, hence $0$, so $\delta W = 0$. [hand]
- **Section 5 (first coefficient).** Confirmed. $\dot\theta' = z^{k-1}W^{-1/2}(z^2/2 - W_1/(2W))$ (re-derived). $\mathcal P = (z^{k+2} - wz^k)/6$ (re-derived from the expansion at infinity: $z^{k+2}/6 - wz^k/6 + O(z^{k-1})$ with the $z^{k-1}$ coefficient zero because $\mathcal P$ vanishes to order $k$). $W_1(0)/w_0 = kw/3$ and $\mathcal E'/\mathcal E = kw/6$. [hand]
  Numerical: $k = 2$: $c_1 = \pi^2/12$ (closed form, §5 below). $k = 3$: fit $c_1 = 3.5137378$, note $3.513737804$. $k=4$: fit $c_1 = 9.09143748$, note $9.091437481$. [numerical]
- **Section 7 remark on $W_1(X)$.** For $k=2$ the formula gives $W_1 = 2w^2/3$, hence $E_\nu/E = 1 + w/(12\nu^2)$, which is the first term of the closed form $4\nu\tan(\pi/4\nu)$; consistent. I did not re-derive the general $W_1(X)$ formula. [hand for $k=2$]
- **Section 8 (second coefficient).** The derivation of $\ddot\theta'$ is correct (re-derived: $\ddot\theta' = z^{k-1}W^{-1/2}(\frac34 a_1^2 - a_2)$ with $a_1 = W_1/W - z^2$, $a_2 = W_2/(2W) - z^2W_1/W$; this gives the displayed formula). The constant $p_k = \frac{(5k-14)w^2-4w'}{180}$ is correct (re-added). The relation $c_2 = k^2w^2/72 + 7kw^2/180 + kw'/90$ is correct (re-derived from $\mathcal E''/\mathcal E = W_2/(2w_0) - k^2w^2/36$). [hand]
  Not re-derived: the expansions at infinity $[z^k](\ddot\theta\sqrt W)_\infty = -\frac2{15}w^2 + \frac1{30}w'$ and $[z^k](f\,zW'/W)_\infty = ((k+2)w^2-2w')/36$. Numerics support the final $c_2$ (below).
  Numerical: $k=2$: $c_2 = \pi^4/120$ (closed form, §5 below). $k=3$: fit $c_2 = 12.9022315$, note $12.90223152$. $k=4$: fit $c_2 = 76.5326787$, note $76.53267899$. [numerical]
- **Section 9 (third coefficient).** The third coefficient and the $\log$ form are, according to the note, computer algebra plus rational reconstruction, and I did not re-derive them. Lemma 4 (odd polynomial $R_m$) and the Lagrange–Bürmann formulas are not checked. Numerically: the $\log$ coefficients $L_2, L_3$ match:
  - $k=3$: $L_2$ fit $6.72905484$, predicted $6.72905484$; $L_3$ fit $18.6151$, predicted $18.61506$.
  - $k=4$: $L_2$ fit $35.2055613$, predicted $35.2055613$; $L_3$ fit $205.481$, predicted $205.4805$ (with $w'' = w_{k-4}$ included, $= 832.437$).
  [numerical; these agree to 5 to 7 significant digits]
- **Section 6 table.** Agrees with my fits for $k=2,3,4$. [numerical]
- **Section 7 remarks.** The argument that $w_{k-2} \ge 0$ from $\mathcal E(\varepsilon)\ge\mathcal E(0)$ is correct (since $(n+k/2)^kC \ge E_1(k)$ by Theorem A(1)). The zero-movement formula $z_j'(0) = (w x_j - x_j^3)/6$ follows from $\mathcal P/x^{k-1}$ (re-checked); its numerical values were not checked. The literature remark (Christiansen–Rubin) is not checked.
- **Lemma 1 vs. the limit: $\varepsilon = 1/(4\nu^2)$ vs $(2n+k)^{-2}$.** With $N = 2\nu = 2n+k$ these agree. [hand]

## 4. Note 10 (even orders, class 2)

- **Odd-width identity (Lemma, §2).** Confirmed by hand. I re-derived: $A' = -\frac12t^{a-1}QD$ with $D = ((k+2)t-k)Q + 4t(t-1)Q'$ (the algebra checks: $A' = t^{a-1}Q[(a-(a+1)t)Q + 2t(1-t)Q']$ and $-\frac12 D = (a-(a+1)t)Q + 2t(1-t)Q'$ with $k = 2a$); $\Psi^2 = (2\nu)^{2a}A/Q(0)^2$ (since $(2\nu)^{2a}t^a = z^{2a}$); the ratio $\Psi'^2/(E'^2-\Psi^2) = \varepsilon z^2t^{a-2}/((1-t)\tilde V)$ using $N^2 = 4/\varepsilon$; $W_\nu(X) = \varepsilon^{1-a}\tilde V(\varepsilon X)$ monic of degree $a-1$. For $a = 1$, $n = 1$: $Q = 1$, $\varepsilon = \frac14$, $\Psi = z\sqrt{1-z^2/4}$, $E' = 1$, and $E'^2 - \Psi^2 = (1-z^2/2)^2 = \Psi'^2(1-z^2/4)$, so the identity holds. [hand]
  Inputs taken from the paper, not re-derived: Proposition 2.3(3) (I read its statement at `paper/main.tex` line 233: for class 2, even $k$, $D^2 \mid A - \sqrt L$ with $\deg\tilde H = \ell - e$ and $e = n \bmod 2$, which matches the note's use with $e = 1$) and Theorem 2.1(3) (not read).
- **Convergence of $\Psi$ and the square root.** Confirmed. For $|z| < 2\nu$, $\operatorname{Re}(1-\varepsilon z^2) > 0$, so the principal square root is analytic there; $\Psi$ is analytic in the disc since $a$ is an integer. $\Psi^2 = z^{2a}p_n(x/n)$ with $x = 2n\arcsin(z/2\nu)\to 2z$ and $p_n(x/n) \to g_a(x/2)^2$ (uniqueness of the class-2 extremal, from 01 Theorem C), so $\Psi^2/z^{2a} \to g_a(z)^2$ locally uniformly. Every limit $h$ of the normal family $\Psi/z^a$ satisfies $h^2 = g_a^2$ and $h(0)=1$, so $(h-g_a)(h+g_a) = 0$ and $h = g_a$ by the identity theorem. [hand]
- **Implicit function step.** Confirmed in outline: the paths in 09 are fixed compact arcs, so they lie in $|z| < 2\nu$ for large $n$; the neighbourhood $U'$ of 09 for order $a$ is the same for odd and even $n$. The uniqueness part of the IFT then identifies $w_\nu = w(1/(4\nu^2))$. [hand]
- **Consequences.** $C_{2a,n,2} = 4^a\mathcal E_a(\varepsilon)^2/(n+a)^{2a}$ with $\varepsilon = (n+a)^{-2}$, and $\mathcal E_a(\varepsilon)^2 = E_1(a)^2(1 + 2c_1\varepsilon+\dots)$, $2c_1 = aw_{a-2}/3$: correct. [hand]
- **Closed forms.** $a=1$: $C_{2,n,2} = 4/(n+1)^2$. Checked at $n=1$ by hand: $\min_s \max_t 4t(1-st)$ over $s\le1$ is $1$ at $s = 1$. [hand]
  $a = 2$: $\mathcal E_2(\varepsilon) = 2\varepsilon^{-1/2}\tan(\pi\varepsilon^{1/2}/2)$ (re-derived from the closed form for $k=2$ in §5 below) and $C_{4,n,2} = \frac{64}{(n+2)^2}\tan^2\frac{\pi}{2n+4}$. Checked at $n = 0$ ($=16$) and $n=1$ ($=64/27$, by hand) and numerically for $n = 1..5$ (table in §5). [hand + numerical]
- **Section 4 numerical test** (`numerics/class_two_even_orders.py`) for $a = 3,4,5$ and the odd widths: not checked (I did not run the repo's script and did not repeat the $a\ge3$ tests).
- **Section 5 (conjecture)** for non-integer $a$: not checked; it is stated as a conjecture by the note.
- **Citations** Kravitz–Steinerberger, Gaitán–Garzón–Madrid (Thm 1.4; the even-width doubling identity, which is also proven in 01 Thm B), Richardson: not checked (sources not opened).

## 5. Numerical work (my own code, `reviews/code/`)

Solver: `remez_finite.py` (Remez with Chebyshev basis, 45 digits; weight $t^{k/2}$, constraint $P(0)=1$, $E_\nu = (2n+k)^k\min\max t^{k/2}|P|$). Runs: `sweep.py`, `fit.py`, `fit_log.py`, `lemma1_check.py`, `class2_lp.py`. Output files: `k3.txt` (n = 10..40), `k4.txt` (n = 10..40). For $k = 1, 2$ the sweep output was printed to the terminal (n = 0..12).

Results:

1. **$k = 1$**: $E_\nu = 1$ to about $10^{-33}$ for $n = 1..12$. So $(n+\frac12)C_{1,n,1} = 1$, as 09 says. [numerical]
2. **$k = 2$**: $E_\nu = 4\nu\tan(\pi/(4\nu))$ with $\nu = n+1$, agreeing to $10^{-37}$ or better for $n = 0..12$. So the finite constants of class 1 at $k=2$ equal the Richardson closed form, and $E_1(2) = \pi$. [numerical; the closed form itself is a conjecture from numerics, not proven]
   Expansion of the closed form (by hand; checked with mpmath at $\varepsilon = 10^{-4}$ and $10^{-6}$): $E_\nu/\pi = 1 + \frac{\pi^2}{12}\varepsilon + \frac{\pi^4}{120}\varepsilon^2 + O(\varepsilon^3)$, with $\varepsilon = (2n+2)^{-2}$. Numerically $(E/\pi - 1 - \pi^2\varepsilon/12)/\varepsilon^2 = 0.811823$ at $\varepsilon=10^{-4}$ and $0.811743$ at $10^{-6}$, against $\pi^4/120 = 0.8117424$. [hand + numerical]
3. **$k = 3$** (fit of $E_\nu$ in powers of $\varepsilon = (2n+3)^{-2}$ on $n = 15..40$, degrees 4–7): $E_1(3) = 16.1618155826$, $c_1 = 3.5137378$, $c_2 = 12.9022315$, $L_2 = 6.72905484$, $L_3 = 18.6151$. Predictions from 09: $E_1(3) = 16.1618155826$ (table), $c_1 = 3.513737804$, $c_2 = 12.90223152$, $L_2 = 6.72905484$, $L_3 = 18.61506$. [numerical]
4. **$k = 4$** (degrees 5–6, $n = 15..40$): $E_1(4) = 115.407955246$ (= table and the note's $115.407955\ldots$), $c_1 = 9.09143748$ (pred $9.091437481$), $c_2 = 76.5326787$ (pred $76.53267898$), $L_2 = 35.2055613$ (pred $35.2055613$), $L_3 = 205.481$ (pred $205.4805$). [numerical]
5. **Lemma 1 identity** for $(k,n) = (2,4), (3,5)$: monic-polynomial residual $\le 4\cdot10^{-31}$. [numerical]
6. **Class 2, $k=4$** (LP on a 6000-point grid, `class2_lp.py`) against $64\tan^2(\pi/(2n+4))/(n+2)^2$: $n=1$: $2.3703695$ vs $2.3703704$; $n=2$: $0.6862912$ vs $0.6862915$; $n=3$: $0.2702663$ vs $0.2702664$; $n=4$: $0.1276373$ vs $0.1276387$; $n=5$: $0.0680423$ vs $0.0680426$. Agreement to $\sim 10^{-5}$ relative, limited by the grid, at both parities. [numerical]

## 6. Gaps, ranked

1. **Lemma 2 of 01 (decay of $h$ off the real axis): withdrawn.** My earlier gap for $a \ge 2$ was wrong. The Phragmén–Lindelöf argument of §2.6 gives $|h(z)| \le C|z|^{-a}e^{|\operatorname{Im}z|}$ for all $a > 0$, and I checked each step. No open gap remains in Lemma 2, the selection rule of Theorem D, or Theorem E's lower bounds.
2. **Missing step in class-2 uniqueness (01 §4): $f(2x_i) = 0$.** Repaired in §2.4 (hand). Not a false theorem; a missing argument.
3. **Input identities from the paper not verified**: $N^2(F-L) = D^2V$ (09 Lemma 1 proof), Proposition 2.3(3) (read, consistent), Theorem 2.1(3) (not read). The numerical checks of the consequences support them.

No gap remains that would make a published theorem false. The only repaired step is the class-2 uniqueness argument (§2.4); the paper-input identities in item 3 remain unchecked. I did not send an early message, because my earlier gap for $a \ge 2$ was withdrawn (§2.6).

## 7. Not done

- The third coefficient of 09 and Lemma 4 were not re-derived (only numerically checked for $k=3,4$).
- The expansions at infinity in 09 Section 8 were not re-derived (the final $c_2$ is numerically checked).
- 10's Section 4 tests for $a = 3, 4, 5$ and the §5 conjecture were not run.
- 01's Section 7 numbers for $k \ge 5$ and the Section 6 descriptions for $k = 5, 6$ were not checked.
- No source outside the worktree was opened (see §0). Citations of Kravitz–Steinerberger, Richardson, Gaitán–Garzón–Madrid, Christiansen–Rubin, Levin, Bernstein, Akhiezer, Ganzburg are unchecked.
- The brief's "attempt before reading the proof" was not followed item by item (see §0).
