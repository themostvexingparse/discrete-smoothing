# Novelty review for Paper A (notes 01, 09, 10)

*26 December 2026, written by an AI system. This is a comparison with the literature, not a review of the proofs. It says only what was found in sources that were actually opened, and where. "Not found" means: not in the places read; it does not mean new.*

## What is compared

Statements (as published on main at `ade738d`):

- **01-A**: for every real $a > 0$ and both classes, $n^aC_j(a,n) \to E_j(a)$, with explicit two-sided bounds for every $n$; $E_j(a)$ is the sharp constant of the weighted point-evaluation problem for even entire functions of exponential type 1.
- **01-B**: $E_2(a) = 2^aE_1(a/2)^2$ (and the finite identity $C_2(a, 2m) = C_1(a/2, m)^2$ for real exponents).
- **01-C**: existence, uniqueness and structure (real simple zeros, equal peaks) of the extremal entire function; convergence of the finite extremals.
- **01-D**: integer order: the polynomial $W$, $E_1(k) = k\sqrt{W(0)}$, the finite system of $k-1$ equations, the selection rule.
- **01-E**: bounds by Bessel functions.
- **09**: $(n + k/2)^kC_{k,n,1}$ is analytic in $(2n+k)^{-2}$; the first and second coefficients (by hand), third (one computer-algebra step), fourth (computer algebra); the displacement of the zeros; $w_{k-2} \ge 0$.
- **10**: class 2 at even orders $k = 2a$: one analytic function for even and odd widths.

The finite quantity is, in other words, an $L^\infty$ Christoffel function at a zero of a power weight, or the sharp constant of a Schur-type inequality: $2^{-k}C_{k,n,1} = \min\lbrace \max_{[0,1]} t^{k/2}|P(t)| : \deg P \le n,\ P(0) = 1\rbrace$.

## Summary table

| Source | 01-A | 01-B | 01-C | 01-D | 01-E | 09 | 10 |
|---|---|---|---|---|---|---|---|
| Ganzburg, *Sharp constants* I-VI | framework applies, case not treated (see 1) | not found | not found | not found | not found | not found | not found |
| Moale-Yuditskii, arXiv 1002.2060 | not found | not found | not found | related representation of the finite problem (see 2) | not found | not found | not found |
| Eremenko-Yuditskii, arXiv 1109.1464 | not found | not found | related (comb functions) | related representation of the finite problem (see 3) | not found | not found | not found |
| Levin-Lubinsky, $L_p$ Christoffel functions | analogue for $p < \infty$ at points with positive weight (see 4) | not found | analogue (see 4) | not found | not found | not found | not found |
| Christiansen-Rubin, arXiv 2409.02623 | not found (different quantity, see 5) | not found | not found | not found | not found | not found | not found |
| Lebedev 1994 | not accessed | not accessed | not accessed | not accessed | not accessed | not accessed | not accessed |
| Bernstein 1930, 1931 | not found (different quantity, see 7) | not found | not found | not found | not found | not found | not found |

Special cases known from the closed formulas (they bound the novelty): 01-A for $k = 1$ (class 1, exact), $k = 2$ (both classes), $k = 4, 6$ in class 2, $k = 3$ in class 1, and $k = 4$ in class 1 (the paper's Corollary 2.5); 10 for $a = 1, 2, 3, 4$ (see 8).

## 1. Ganzburg, *Sharp constants of approximation theory*

Opened: I (arXiv 1901.04400), II (1901.04458), III (1902.10215), IV (2002.10512), V (2007.08439), VI (2103.09368), and *Asymptotics of sharp constants in Markov-Bernstein-Nikolskii type inequalities with exponential weights* (2103.09371). Read: abstracts, introductions, the list of problems in IV, Section 7.1 of IV, Theorem 4.1 of II, the definition of the weighted spaces in VI.

- **The framework fits 01-A.** IV, Section 2.3 ("Sharp constants in approximation theory and analysis") lists among the problems covered "A2.2. Schur type inequalities for a nonweighted space $F^{(1)}$, a weighted space $F^{(2)}$"; our quantity is a sharp constant of this kind (point evaluation $D$ at 0, weighted sup norm). IV, Corollary 7.1 (Section 7.1, "Inequalities for approximating elements"), parts (v) and (vi), gives the limit equality between the polynomial constants on growing domains and the entire-function constant **under Conditions C3.1) (or C3.1.1)) and C10.1) or C12.1)** (approximation of entire functions by polynomials in the space, and a compactness condition). So the limit part of 01-A would be a special case of IV, Corollary 7.1 (vi), once these conditions are verified for the space with norm $\sup |x|^a|f(x)|$ on $[-n, n]$ (in the variable $z = N\sqrt t$ the finite problem is a problem for even algebraic polynomials on $[-N, N]$ with weight $|z|^a$ there).
- **The case itself is not treated.** IV's worked examples are Examples 7.2-7.4 (Problem A), 7.10-7.12, 7.17, 7.18; none has a weight inside the sup norm. In II, Theorem 4.1 and in VI the weighted spaces are $L_{r,W}$ with $\|F\|_{L_{r,W}} = (\int |F|^rW)^{1/r}$ and, for $r = \infty$, the unweighted ess sup (VI, definition before (1.1); II, (4.1)): for $p = \infty$ the weight disappears, so these results do not contain our problem.
- 01-A's bounds for every $n$, the class 2 statement, and 01-B to 01-E, 09, 10: not found in the parts read.

## 2. Moale, Yuditskii, *On complex (non analytic) Chebyshev polynomials in $\mathbb C^2$*, arXiv 1002.2060

Opened and read in full (Sections 1-4). Proposition 1.2 represents the monic polynomial of least deviation from zero on $[0,1]$ with weight $t^\alpha(1-t)^\beta$ (for a fixed degree) through a conformal map onto a comb-like domain (strip with $n+1$ horizontal cuts), and (1.3) gives its norm as $e^{-C_n(\alpha,\beta)}$. With $\alpha = k/2$, $\beta = 0$ (class 1) or $\alpha = k/4$, $\beta = e/2$ (class 2), this is the minimax polynomial $Q_\ast$ of the paper's Lemma 3.2. Theorem 1.4 gives only the $n$-th root asymptotics $\lim L_n^{1/n}$ in the regime where $\alpha, \beta$ grow proportionally to $n$. Our constants involve also the value $Q(0)$ at the zero of the weight, and our regime is fixed $\alpha$: **01-A to 01-E, 09, 10 not found**; the finite problem's representation is related (Proposition 1.2).

## 3. Eremenko, Yuditskii, *Comb functions*, arXiv 1109.1464

Opened; read Sections 6 and 7 in full, the rest by keyword. Section 6, item 3, Lemma 3: $x^\alpha(1-x)^\beta J_n(x) = Le^{\phi}$ with $\phi$ a conformal map onto a V-comb region, for the monic polynomial of least deviation with weight $x^\alpha(1-x)^\beta$ (the same object as in Moale-Yuditskii). Section 6, item 1 treats entire functions of exponential type bounded by 1 on $x < 0$ and by $B$ on $x > 0$ (maximal value at a point), a different extremal problem. The paper describes extremal polynomials and entire functions as $\cos$ of comb maps in general (MacLane-Vinberg class). Our extremal function ($z^kg = E\sin\theta$, Theorem D of 01) is of this general type, but **the problem of 01 (weight $|x|^a$, normalization at the zero of the weight) is not treated; 01-A to 01-E, 09, 10 not found**.

## 4. Levin, Lubinsky, *$L_p$ Christoffel functions, $L_p$ universality, and Paley-Wiener spaces*, J. Anal. Math. (2015), DOI 10.1007/s11854-015-0008-2

Opened (preprint on Lubinsky's page, March 2013), read Section 1. Theorem 1.1 (unit circle) and Theorem 1.3 (the interval): for $0 < p < \infty$, regular measures, at a Lebesgue point with $\omega'$ lower semicontinuous, $\lim n\lambda_{n,p}(\omega, z_0) = 2\pi E_p\omega'(z_0)$, with $E_p = \inf\lbrace \int|f|^p : f \in L^p\text{ Paley-Wiener},\ f(0) = 1\rbrace$ (their (1.3)); Theorem 1.1 (b), 1.3 (b): universality of the extremal polynomials. This is the **analogue of 01-A and 01-C for $p < \infty$ at points where the weight is positive** (when $\omega'(z_0) = 0$ it only gives the limit 0). Our case ($p = \infty$, weight $|x|^a$ inside the norm, point at its zero) is **not found**. 01-B, 01-D, 01-E, 09, 10: not found.

## 5. Christiansen, Rubin, *Chebyshev polynomials related to Jacobi weights*, arXiv 2409.02623

Opened, read Sections 1 and 5 and the statements. Theorem 1.1 (Bernstein's asymptotics of $\min\sup w|\prod(x - a_k)|$ for weights $w_0\prod|x - b_k|^{s_k}$ with zeros allowed), Theorem 1.2 (Bernstein, Jacobi weights), Theorem 1.4 (monotonicity of the Widom factors $W_n(\alpha,\beta)$, whose limit is $2^{1-\alpha-\beta}$ as the degree grows), Conjecture 5.2. These concern the norm of the monic weighted Chebyshev polynomial. Our constant is $C = 2^k\sqrt L/|Q(0)|$, the norm divided by the value at the zero of the weight; its asymptotics are not determined by the Widom factor. **01-A to 01-E, 09, 10 not found.**

## 6. Lebedev, *Zolotarev polynomials and extremum problems*, Russ. J. Numer. Anal. Math. Modelling 9 (1994) 231-263, DOI 10.1515/rnam.1994.9.3.231

**Not accessed.** Tried: the DOI link (no content retrieved; the journal is behind a paywall) and a web search for an open copy (none found; the bibliographic data were confirmed from the reference list of arXiv 1903.09443). The paper's use of Lebedev goes through Gaitán-Garzón-Madrid, arXiv 2604.25074, Section 4.1, as stated in the paper. Lebedev's Zolotarev polynomials concern the explicit formulas for $k = 3, 4$ (class 1) and $k = 6, 8$ (class 2); they would be relevant to the special cases in 8, not to the general statements.

## 7. Bernstein, *Sur les polynômes orthogonaux relatifs à un segment fini*, J. Math. Pures Appl. (9) 9 (1930) 127-177 and (seconde partie) 10 (1931) 219-286

Opened from Numdam (`JMPA_1930_9_9__127_0`, `JMPA_1931_9_10__219_0`), scanned with a poor OCR layer; searched by keyword and read the introductions and the section headings of Chapters I and III. Bernstein studies the minimal deviation $L[f]$ of the product of a weight $f$ with a monic polynomial (1930, after (12): "le minimum de l'écart du produit"), its asymptotics, and (1931, Chapter III) the extension to weights $t(x) = t_0(x)|x - b_1|^{\beta_1}\cdots|x - b_k|^{\beta_k}$ that may vanish or be infinite (1931, (117)), with Jacobi polynomials as the main example. This is the Widom-factor asymptotics summarized in Christiansen-Rubin, Theorems 1.1 and 1.2. We found no statement about the value of the extremal polynomial at a zero of the weight, about the problem with $P(b) = 1$ at a zero $b$ of the weight, or about entire functions in the limit. **01-A to 01-E, 09, 10 not found** (with the caveat of the poor OCR: a statement could have been missed in the formulas).

## 8. Known special cases (sources opened for 01 and for this review)

- $k = 1$, class 1: $(n + \frac12)C_{1,n,1} = 1$ exactly (Kravitz-Steinerberger, arXiv 2007.13700, Theorem 1); the local Schur inequality at an endpoint with weight $|x - a|^{1/2}$ is Kalmykov, Nagy and Totik, arXiv 1402.5288, Theorem 1.2. (The author list was checked against the arXiv record; the theorem number was not rechecked.)
- $k = 2$: class 1 from Richardson's formula (arXiv 2310.09713, Theorem 1); class 2 from Kravitz-Steinerberger (Theorem 2). This includes the first and second coefficients of 09 for $k = 2$ (expansion of the tangent).
- Class 2, $k = 4, 6$: Gaitán-Garzón-Madrid, arXiv 2604.25074, Remarks 1.5 and 1.8 (asymptotics of their closed formulas, Theorems 1.4 and 1.7); $k = 3$ in class 1 via their Theorem 1.12 and the doubling identity.
- $k = 4$, class 1: the paper's Corollary 2.5.
- 10 for $a = 1, 2$: from the closed formulas of Kravitz-Steinerberger and Gaitán-Garzón-Madrid, Theorem 1.4, which hold for both parities. For $a = 3$: Gaitán-Garzón-Madrid, Theorem 1.7 gives $C_{6,n,2}$ for every $n$ by one formula, and Theorem 1.12 with the doubling identity relates its even widths to $C_{3,m,1}$; for $a = 4$ the paper's Theorem 2.6 (parameter $\mu/M = 2/(n+4)$, the parameter of Theorem 2.4 at width $n/2$ in each case). In these cases the two parities are already covered by one parametrization; 10 for $a \ge 5$ was not found.
- 01-B: the finite doubling identity $C_{2k,2n,2} = C_{k,n,1}^2$ for integer orders is due to Gaitán-Garzón-Madrid (quoted in the paper's introduction as their Theorems 1.7, 1.10, 1.12); the real-exponent version and the identity for the entire-function constants were not found.

## 9. Other sources found during the search

- Danka, Totik, *Christoffel functions with power type weights*, J. Eur. Math. Soc. 20 (2018) 747-796, DOI 10.4171/JEMS/776 (arXiv 1504.03968; abstract, introduction and Section 7 read): **$L^2$** Christoffel functions at the zero of a power weight $|z - z_0|^\alpha$, asymptotics through Bessel functions. The closest analogue of 01-A we found; it does not treat the sup norm.
- Ganzburg, *Asymptotics of sharp constants in Markov-Bernstein-Nikolskii type inequalities with exponential weights*, arXiv 2103.09371: exponential weights, coefficient functionals; not our case.
- Christiansen, Eichinger, Rubin, Zinchenko, *Weighted residual polynomials on a circular arc*, arXiv 2602.05428: normalization at a point outside the set; not our case.
- Alpan, Zinchenko, *Lower bounds for weighted Chebyshev and orthogonal polynomials*, arXiv 2408.11496: Widom factors with zeros of the weight; norms, not values at the zeros.

## Conclusion

For no statement of 01, 09 or 10 did we find a source that contains it, except the special cases listed in 8. The nearest results are: Ganzburg IV, Corollary 7.1 (vi), as a general framework from which the limit part of 01-A would follow after verifying its conditions for a weighted sup norm (not done there or here); Danka-Totik for the $L^2$ analogue at a zero of a power weight; Levin-Lubinsky for $L_p$, $p < \infty$, at points of positive weight. Lebedev 1994 was not accessed. Bernstein 1930-31 was read only through a poor OCR layer.
