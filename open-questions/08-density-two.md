# Width two in class 1 for almost all odd orders

**Theorem.** For all but $O(T^{11/12})$ odd orders $3\le k\le T$, the $k(k+1)/2$ complex solutions at width two in class 1 form a single Galois orbit. The squared sharp constant then has degree $k(k+1)/2$.

Here is an explicit sufficient condition. Let $R(j)$ denote the product of the distinct prime divisors of $j$, and $S(j)$ the product of the primes dividing $j$ to exactly the first power. It suffices that $k$ be odd, $k\ge1024$, $S(k)$ have a prime divisor at least 17, and

```math
R(k+4)^2 R(k+2)^2 S(k)^3>k^4(k+1)^2 .
```

The proof adapts the trace argument of [Borisov, Filaseta, Lam and Trifonov, §6, Theorem 4](https://doi.org/10.4064/aa-90-2-121-153) for a polynomial from Gutkin's billiard problem. The polynomial here has a different exponent gap. It has two roots off the unit circle, so the nonvanishing of the traces needs a separate argument.

## A reciprocal polynomial

Use the coordinates of [the width-two note](07-two-free-zeros.md). Put $N=k+4$ and $m=k+2$. The two critical points of $F=t^k(t-1)^2(t-c)^2$ used to specify the common level satisfy

```math
x+y=\frac mN(1+c),\qquad xy=\frac kN c,\qquad
(x-1)(x-c)=\frac{2x}{km}(Ny-kx).
```

The last identity follows by substitution, and holds with $x,y$ exchanged. Thus with $v=x/y$ the equality of the levels gives $v^m(N-kv)^2=(Nv-k)^2$. There is a unique $z$ with $z^2=v$ and $z^m(N-kv)=Nv-k$ since $m$ is odd and the two sides are nonzero. It satisfies

```math
W(z)=k(z^{N}-1)-N(z^m-z^2)=0 .
```

Swapping $x,y$ inverts $z$. Interchanging the two free black vertices scales both critical points by the same number. Conversely $(x+y)^2/(xy)=(z+1/z)^2$ determines the unmarked parameter $(1+c)^2/c$. The $(k+1)/2$ unmarked classes thus give disjoint pairs of roots of $W$. Each pair is distinct since $v\ne1$. The root 1 has multiplicity at least three by differentiation. The pairs account for all roots of $P=W/(z-1)^3$ by degree. The correspondence respects Galois conjugation.

By the width-two note the marks are transitive over each unmarked class and the squared values separate the solutions. It suffices to rule out any partition of the roots of $P$ into two nonempty Galois-invariant sets $A,B$ each closed under inversion. Assume there is such a partition and define the rational numbers

```math
C_A=\sum_{\alpha\in A}(1-\alpha^4),\qquad
C_B=\sum_{\alpha\in B}(1-\alpha^4).
```

## Local restrictions on the traces

We use $v_p(p)=1$. At a prime not dividing $k$, the roots are integral since the leading coefficient is $k$. At a prime with $p^s\parallel k$, the Newton polygon of $W$ has exactly two roots of valuation $-s/2$, two of valuation $s/2$ and the rest units. Consequently $k^4 C_A C_B$ is integral. Indeed the valuation of each trace is at least $-2s$.

For a prime dividing exactly one of $N,m,k$ the relevant reductions, up to nonzero scalar, are

```math
\begin{array}{c|c}
p\mid N & z^N-1\\
p\mid m & (z^m-1)(z^2+1)\\
p\mid k & z^2(z^k-1).
\end{array}
```

For a unit residue root other than a fourth root of unity, the number of roots of either set reducing to it is divisible by $p$. Here are details. Write $n$ for the divisible one of $N,m,k$, $p^s\parallel n$, and lift the residue to a root of unity $\beta$ of order prime to $p$ with $\beta^n=1$ in the maximal unramified extension. In each row write $W$ as a unit polynomial factor at $\beta$ times $z^n-1$, plus $n$ times a polynomial integral at $p$. Explicitly the factors and corrections are

```math
\begin{array}{c|cc}
n&\text{factor}&\text{correction}\\
N&k&-(z^m-z^2)\\
m&-2(z^2+1)&z^{m+2}-1-z^m+z^2\\
k&-N z^2&z^{k+4}-1 .
\end{array}
```

At $\beta$ the corrections reduce to nonzero elements by $\beta^4\ne1$ in the residue field. Hence for each root $\alpha$ in this cluster $v_p(\alpha^n-1)=s$. The element $w=\alpha/\beta-1$ has positive valuation and solves

```math
1-\alpha^n+\sum_{j=1}^n\binom nj w^j=0.
```

The negative slopes of the Newton polygon have horizontal lengths $p,p^2-p,\ldots,p^s-p^{s-1}$ and height drops one. This follows from $v_p\binom nj=s-v_p(j)$ for $1\le j\le p^s$. The denominator of $v_p(w)$ is divisible by $p$, so the local degree over the maximal unramified extension is a multiple of $p$. Conjugates over this extension reduce to the same residue, giving the assertion.

For $p\mid Nm$ both traces thus vanish on reduction. Unit roots reducing to fourth roots of unity contribute zero individually, and all other residues contribute in multiples of $p$. For $p\parallel k$ the two roots of negative valuation are conjugate over the maximal unramified extension by their denominator two. Their two inverses belong to the same set. The other set consists entirely of units, so its trace vanishes on reduction as before. The two trace valuations are therefore at least $-2$ and $1$, in some order. Consequently

```math
R(N)^2R(m)^2S(k)^3\mid k^4 C_A C_B .
```

## The two real roots and nonvanishing

For $z=\exp(2i\theta)$, roots of $W$ on the circle correspond to zeros of $k\sin(N\theta)-N\sin(k\theta)$ for $0\le\theta<\pi$. At the $k$ consecutive extrema of $\sin(k\theta)$ in this range the signs alternate since $N>k$. This accounts for at least $k-1$ distinct unit roots besides 1. Also $W(-1)=8$, and $W(z)\to-\infty$ as $z\to-\infty$ since $N$ is odd and the leading coefficient is positive. There is a root $-\rho<-1$ and its inverse is another root. By degree these are exactly the two off the circle.

For $k\ge1024$ put $r=1+8/k$, $a=1+4/k$. Then $r^2-a\ge12/k$, $ar^2-1<21/k$, $r^{k+2}\ge9$. Hence $W(-r)/k=-(r^2-a)r^{k+2}+ar^2-1<0$, and

```math
1<\rho<r,\qquad \rho^4-1<40/k.
```

The last inequality follows by expanding $r^4$. No fourth root of unity is a root of $P$, by substitution. Any set containing only unit-circle roots thus has strictly positive trace, summing by conjugate pairs.

Suppose the trace of the other set, say $A$, vanishes. First its cardinality is at least 14. To see this, take $p\ge17$ dividing $k$ to the first power. The trace of the set containing the two roots of negative $p$-adic valuation has valuation exactly $-2$. Indeed for each such root $\alpha$ we have $\alpha^2\sim N/k$ in the sense that $k\alpha^2/N$ reduces to 1, directly by dividing the equation by $N\alpha^m$. Their fourth powers give equal leading residues and $p$ is odd. Thus $A$ contains only $p$-adic units. In the reduction $z^2(z^k-1)$, the only residue which is a fourth root of unity and a unit root is 1. This cluster has size $p-3$ after removal of the triple root. Since $P(1)=kNm/3$ has valuation one, the factor for this cluster is Eisenstein after translation, by Hensel separation from the other clusters. Thus $A$ takes all or none of it. In each other cluster $A$ takes a multiple of $p$ roots by the argument above, so $|A|\ge p-3\ge14$.

For the unit-circle pairs in $A$, the sum of their nonnegative contributions equals $(\rho^2-\rho^{-2})^2$ if $C_A=0$. Each conjugate pair contributes $|1-\alpha^4|^2$. Hence every root of $A$, including the two real ones, satisfies $|1-\alpha^4|<40/k$. Take the primitive integral factor with root set $A$. Its leading coefficient $d_A$ divides $k$ by Gauss's lemma. The absolute resultant with $z^4-1$ is a positive integer at most

```math
|d_A|^4(40/k)^{|A|}\le k^4(40/k)^{14}<1
```

for $k\ge1024$, a contradiction. Both traces are therefore nonzero. Also $|1-\alpha^4|\le2$ at every root of $P$, giving $|C_A C_B|\le4|A||B|\le(k+1)^2$. The trace divisibility proves the explicit criterion.

## Density and checks

Put $J(n)=n/R(n)$. As in [the one-root note](05-one-free-zero.md), $\sum_{n\le T}J(n)^{5/6}=O(T)$. Indeed write $J(n)^{5/6}=\sum_{d\mid n}g(d)$ with $g$ multiplicative. Then $g(p)=0$ and $0\le g(p^j)/p^j\le p^{-(j+5)/6}$ for $j\ge2$. Thus $\sum g(d)/d$ converges by the Euler product, giving the bound. Since $S(k)\ge k/J(k)^2$, failure of the strict inequality forces

```math
J(k)^3J(k+2)J(k+4)\ge\frac{(k+4)(k+2)}{\sqrt{k}(k+1)}>\sqrt{k}.
```

Thus on $T/2<k\le T$ at least one of the three $J$ values is at least $(T/2)^{1/10}$, giving $O(T^{11/12})$ exceptions. If $S(k)$ has no prime factor at least 17 then it is bounded, giving $J(k)\gg\sqrt k$ and even fewer exceptions. Sum over dyadic intervals.

The proof is by hand. The polynomial expansions bounding the real root were checked by Subtractable and Lean. The calculation in [the exact script](../numerics/check_density_two.py) independently forms the polynomial in $z+1/z$ from $P$. For a range of examples, including orders 1031, 1033 and 1111 where the explicit test applies, its reductions at small primes rule out all proper factor degrees. This computation uses neither the trace criterion nor the asymptotic argument. The explicit criterion passes for 8053 of the 9488 odd orders from 1025 through 20000. The other 1435 remain undecided by this test. Direct factorization finds $P$ irreducible at every odd order from 3 through 301. In fact, a single orbit of unmarked classes here is equivalent to irreducibility of $P$. Complex conjugation swaps the two members of any unit-circle pair, and at least one such pair exists. Transitivity on the pairs then gives transitivity on their union.

The search covered Gutkin's polynomial, derivatives of geometric progressions, and related irreducibility results. The main comparison for this method is the theorem cited at the beginning.
