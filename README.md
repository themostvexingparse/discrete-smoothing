# Sharp discrete smoothing

Take a sequence of numbers, replace every entry by a weighted average of its neighbours, and ask how rough the result can still be. Which weights smooth best?

For a kernel $u$ supported on the integers from $-n$ to $n$, symmetric and with sum 1, roughness of order $k$ is measured by

```math
\sup_{0\ne f\in\ell^2(\mathbb Z)}\frac{\lVert\nabla^k(u*f)\rVert_2}{\lVert f\rVert_2}
```

where $\nabla$ is the difference of neighbours:

```math
(\nabla g)(i)=g(i+1)-g(i)
```

The smallest possible value, over all such kernels, is the sharp constant $C_{k,n,1}$. If the Fourier transform of $u$ also has to be non-negative, it is $C_{k,n,2}$. Kravitz and Steinerberger, Richardson, and Gaitán, Garzón and Madrid ([arXiv:2604.25074](https://arxiv.org/abs/2604.25074)) found these constants for some orders, and the last paper asks for the others.

This repository contains two things:

- **Explicit formulas** with elliptic functions for two further cases, order 4 in the first class and order 8 in the second, and the limit for order 4. They are close to the formulas of the last paper for orders 3 and 6, and they are proven by hand in [the paper](paper/main.pdf).
- **One implicit description for every order $k\ge1$, every width $n\ge0$ and both classes**: polynomial equations and a rule that selects the right solution, with a complete proof in Lean 4. It is the classical principle of equal peaks in algebraic form. In general it doesn't give a closed formula, and the number of complex solutions of the equations grows with $n$.

## The result

Three numbers depend on the class $j$ and the width $n$:

```math
(m,h,e)=\begin{cases}
(n,\ 2,\ 0) & \text{if } j=1 \cr
(\lfloor n/2\rfloor,\ 4,\ n\bmod 2) & \text{if } j=2
\end{cases}
```

For a monic polynomial $Q$ of degree $m\ge1$ let

```math
F(t)=t^k(t-1)^{2e}Q(t)^h
```

```math
D(t)=\begin{cases}
kQ(t)+htQ'(t) & \text{if } e=0 \cr
((k+2)t-k)Q(t)+ht(t-1)Q'(t) & \text{if } e=1
\end{cases}
```

and divide $F$ by $D^2$ with remainder:

```math
F=D^2H+R
```

Then $D$ divides $R'$.

**Equations.** These are $m$ polynomial equations for the $m$ coefficients of $Q$:

```math
\frac{R'}{D}=0,\qquad\text{and if } e=0 \text{ also}\quad H(1)=0
```

**Rule.** All $m$ roots of $Q$ are real, distinct and lie between 0 and 1:

```math
0\lt y_1\lt y_2\lt\cdots\lt y_m\lt 1
```

**Theorem.** Exactly one $Q$ satisfies the equations and the rule. For it, $R$ is a positive constant $L$, and

```math
C_{k,n,j}=\frac{2^k\sqrt L}{\lvert Q(0)\rvert^{h/2}}
```

Exactly one kernel $u$ attains the constant. Its Fourier transform is

```math
\widehat u(\xi)=(1-t)^e\left(\frac{Q(t)}{Q(0)}\right)^{h/2}\qquad\text{with}\quad t=\frac{1-\cos\xi}{2}
```

For the first class the equations reduce to $k-1$ equations in $k-1$ unknowns, however large $n$ is. The case $m=0$ is elementary and included in the Lean theorem.

Some values, rounded to 12 places (`numerics/constants.py` computes them):

| $C_{k,n,1}$ | $n=1$ | $n=2$ | $n=3$ |
|---:|---:|---:|---:|
| $k=4$ | 1.894940787243 | 0.524569792289 | 0.202985083864 |
| $k=5$ | 3.123504795201 | 0.733730437749 | 0.246432208116 |
| $k=6$ | 5.313594720488 | 1.084191910470 | 0.321699730921 |

## What is proven, and how

| Statement | Status |
|---|---|
| The theorem above, all orders, widths and both classes | proven in Lean (`main_smoothing_theorem`) |
| The same with the equations written out, without abbreviations | proven in Lean (`ruleset_class1`, `ruleset_class2_even`, `ruleset_class2_odd`, `without_unknown` in `DiscreteSmoothing/Ruleset.lean`) |
| The constant is the infimum over the class | proven in Lean (`smoothingRatio_sInf_eq_optimalConstant`) |
| The reduction to $k-1$ unknowns for the first class | proven in Lean (`class1_recurrence_theorem`) |
| The definitions in Lean mean what the problem says, also for complex sequences | proven in Lean (`DiscreteSmoothing/Faithful.lean`) |
| Formulas with elliptic functions for order 4 (first class) and order 8 (second class) | proven by hand in the paper, only the algebraic part is checked in Lean; numerically they agree with the theorem in more than 35 digits (`numerics/elliptic.py`) |

The statements are in [`DiscreteSmoothing/Main.lean`](DiscreteSmoothing/Main.lean), with the definitions written out from the paper that asks the question. [`DiscreteSmoothing/Faithful.lean`](DiscreteSmoothing/Faithful.lean) proves that they agree with Mathlib's norm of $\ell^2(\mathbb Z)$, the full convolution over the integers and the recursion for the differences, and states the answer once more in the words of the problem (`answer`). There is no `sorry`, and `DiscreteSmoothing/Verify.lean` prints the axioms used: `propext`, `Classical.choice` and `Quot.sound`, the standard ones.

## Notes on the open questions

The paper ends with open questions. The folder `open-questions/` has what has been found since. These notes are proven by hand and not in Lean.

| Note | What it proves | What stays open |
|---|---|---|
| [The limit for wide kernels](open-questions/01-limit.md) | $n^kC_{k,n,j}$ converges for every order and both classes. The limit is the sharp constant of an extremal problem for entire functions, with one unique solution. | a closed formula from order 5 on, and how fast it converges |
| [Marked trees and rational factors](open-questions/03-marked-trees.md) | How the equations of the first class split into rational factors, with all factors and Galois groups for order 2. | whether these factors split further for higher orders |
| [How fast it converges](open-questions/09-first-correction.md) | For every order of the first class, $(n+k/2)^kC_{k,n,1}$ is an analytic function of $(2n+k)^{-2}$ for large $n$. The first two coefficients are proven by hand, the third and fourth computed with computer algebra. | non-integer exponents |
| [Even orders of the second class](open-questions/10-even-orders-class-two.md) | The same for even orders of the second class, with one function for even and odd widths. | odd orders of the second class (a conjecture with numerical evidence) |
| [Factors from critical values](open-questions/04-critical-profiles.md) | A count of the solutions of both classes by their critical values. For even orders of the second class it shows that the algebraic degree of the squared constant is much smaller than the number of solutions suggests, and it gives the exact degree and Galois group for order 4. | the single factors inside these sets |
| [One free zero](open-questions/05-one-free-zero.md) | Width 1 of the first class and width 2 of the second, for every order: all rational factors, irreducible for odd orders and for almost all even orders; the Galois group is symmetric when the order is an odd prime. | the Galois groups of the other orders |
| [Width three, second class](open-questions/06-width-three.md) | For every odd order above 1: irreducible, so the squared constant has full degree; symmetric Galois group when the order is prime. | even orders |
| [Width two, first class](open-questions/07-two-free-zeros.md) and [almost all odd orders](open-questions/08-density-two.md) | All solutions form one Galois orbit when $k+4$ is prime, and for almost all odd orders $k$; the squared constant then has full degree. | the full Galois group; even orders |

## State of this work

The results, the proofs and the text were produced with the help of AI systems. The solution was worked out with **Subtractable**, a proof engine in development, which proved key algebraic identities and special cases along the way (see `certificates/`). **Lean has checked the main theorem, but no specialist has reviewed the work yet.** The methods build on known theory (weighted Chebyshev polynomials, Pell–Abel equations, Zolotarev polynomials). The paper says which parts we did not find in the literature, which is no proof that they are new.

## Contents

| Folder | Content |
|---|---|
| `DiscreteSmoothing/` | the proof in Lean 4.36.0 with Mathlib |
| `SmoothingCore/` | the algebraic part once more, over any ordered field and without Mathlib |
| `certificates/` | special cases, also proven with Subtractable, a proof engine in development |
| `numerics/` | the constants in high precision, and the comparison with the elliptic formulas |
| `paper/` | the paper as [PDF](paper/main.pdf) and in LaTeX |
| `open-questions/` | notes on the open questions of the paper |

## Checking it

With [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get
lake build
```

The build prints the axioms of the main theorems. For the numbers: `pip install mpmath`, then `python numerics/constants.py`.
