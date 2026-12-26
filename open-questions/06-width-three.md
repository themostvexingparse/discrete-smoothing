# Width three in class 2 at odd orders

Let $k$ be odd and positive. In class 2 at $n=3$ write $Q(t)=t-c$, $N=k+6$ and $B=k+3$. Here $B$ is the number of solutions in Proposition 5.1. Write $Y$ for the squared value attached to a solution, so that the extremal value is $C_{k,3,2}^2$.

**Theorem.**

1. For every odd $k>1$, the eliminant is irreducible of degree $B=k+3$. The squared values separate all solutions, so the squared sharp constant also has degree $B$. The Galois action is primitive and is doubly transitive if $k\not\equiv1\pmod3$.
2. For every odd prime $k$ the Galois group is $S_{B}$.
3. For $k=1$ there are two quadratics with splitting fields $\mathbb Q(\sqrt{-7})$ and $\mathbb Q(\sqrt{21})$, the second giving the extremal solution.

All groups are over $\mathbb Q$. The proof is by hand with explicit finite checks below.

## An eliminant with convenient end coefficients

Put

```math
F(t)=t^k(t-1)^2(t-c)^4,\qquad
D(t)=Nt^2-((k+2)c+k+4)t+kc=N(t-x)(t-y).
```

Proposition 5.1 of the paper gives $B$ distinct solutions, on which $x\ne y$ and $F(x)=F(y)=L\ne0$. Define a polynomial in $c$ by

```math
G(c)=\frac{F(x)-F(y)}{(x-y)^3}.
```

To see polynomiality, use the operator

```math
\mathcal H(f)=\frac{f(x)-f(y)-(x-y)(f'(x)+f'(y))/2}{(x-y)^3}.
```

The numerator vanishes to order at least three on the diagonal by Taylor expansion. For $f=t^j$ the result is symmetric, homogeneous of degree $j-3$, zero for $j<3$, with coefficients in $\mathbb Z[1/2]$. It is $-f'''(x)/12$ on the diagonal. As $F'(x)=F'(y)=0$, we have $G=\mathcal H(F)$. Express the symmetric polynomials in $x+y,xy$, both affine in $c$ with denominator $N$. Each coefficient of $t^j$ in $F$ has degree at most $N-j$ in $c$. It follows that $G$ has degree at most $B=N-3$ and $N^{B}G\in\mathbb Z[1/2][c]$.

At $c=0$ the two critical points used are 0 and $(k+4)/N$. For the leading term substitute $t=cu$ and send $c$ to infinity. The scaled polynomial $c^{-N}F(cu)$ tends to $u^{k+2}(u-1)^4$, and the two scaled points tend to 0 and $(k+2)/N$. Hence

```math
N^{B}G(0)=4(k+4)^{k+1},\qquad
N^B[c^B]G=4^4(k+2)^{k-1}.
```

So $G$ is an eliminant with exactly the $B$ simple roots in question.

## Two local restrictions

Multiplying the two level equations and using the quadratic $D$ at $0,1,c$ gives

```math
L^2=\left(\frac{kc}{N}\right)^k
     \left(\frac{2(1-c)}{N}\right)^2
     \left(\frac{4c(c-1)}{N}\right)^4,\qquad
Y^2=\frac{4^{2k+5} k^k}{N^N}c^{k-4}(1-c)^6.
```

Here $Y=4^kL/c^4$ and $L$ belongs to $\mathbb Q(c)$ by polynomial division. Thus $kNc$ is a square in that field since $k$ is odd. For every prime dividing $kN$, which is odd, both end coefficients of $N^{B}G$ are units, so all roots are units at such primes. The integer $kN$ cannot be a square. It is odd and congruent to 3 or 7 modulo 8. Choose a prime dividing it to odd order. The norm of $kNc$ has even valuation at this prime, forcing $[\mathbb Q(c):\mathbb Q]$ even. **Every orbit has even size.**

Next use $v=v_2$, normalized by $v(2)=1$, in an algebraic closure. For $w=v(c)\ne0$ the valuations of $x,y$ are $w,0$ in some order by their sum and product. Label them so that $v(x)=w$. Then $v(x-1)=v(y-c)=\min(0,w)$. Using $D(1)=2(1-c)$ and $D(c)=4c(c-1)$ gives $v(y-1)=1$, $v(x-c)=2+w$. Comparing the levels gives

```math
(k+4)w+2\min(0,w)+8=2+4\min(0,w).
```

This precludes $w>0$ and forces $w=-6/(k+2)$ otherwise. The sum of the root valuations is $-6$ by the end coefficients. **Exactly one root is a unit and the other $k+2$ have valuation $-6/(k+2)$.** For the unit root $v(Y^2)\ge4k+10$, whereas all other roots give $4k+4$.

If $G$ is irreducible, this unique valuation singles out one root in its fiber under $c\mapsto Y$. By transitivity all fibers are singletons. The squared values then give the same permutation action and the same splitting field.

The nonunit roots in a rational factor come in multiples of $b=(k+2)/\gcd(k+2,3)$, by the denominator of the valuation. For $k\not\equiv1\bmod3$ the only possible proper splitting would leave a linear factor, contrary to evenness. Moreover a decomposition group at 2 fixes the unique unit root and acts transitively on the others by the same local degree argument. This proves double transitivity. In the remaining case put $q=(k+2)/3$. The $3q$ nonunit roots contribute in multiples of $q$, alongside the single unit root. Since $q$ is odd, evenness allows only the split into degrees $q+1$ and $2q$ if reducible.

Whenever $G$ is irreducible and $k>1$ the action is primitive. Indeed a block containing the unique unit root is stabilized by the decomposition group. Its size is $1\bmod b$ and divides $B$. In the case $B=3q+1$, $q\ge3$, neither $q+1$ nor $2q+1$ divides $3q+1$.

## Excluding a split using primes dividing the total degree

Suppose $k\equiv1\bmod3$ and that $G$ is reducible. Then it has a rational factor of degree

```math
D_0=(N-1)/3
```

by the valuation argument at 2 and the even orbit sizes. Here $N=k+6$ is prime to 6. We will prove that for every prime $p\mid N$,

```math
D_0\equiv 0,\quad -3/2,\quad\text{or}\quad -3\pmod p .
```

Since $D_0\equiv-1/3$, this forces $p=7$. One further look at the local degrees will exclude $N=7^s$ for $s>1$.

### Rescaling at a prime of N

Write $N=p^s m$ with $p\nmid m$, $p\ge5$. Work over the maximal unramified extension $K$ of $\mathbb Q_p$ and adjoin $\pi$ with $\pi^2=N$. Use $v(p)=1$, so $v(\pi)=s/2$. Every irreducible factor over $K(\pi)$ of a polynomial with integral roots stays within one residue class, since the residue field is algebraically closed and conjugation preserves valuations. The value group of $K(\pi)$ is $(1/e)\mathbb Z$, where $e=1$ for even $s$ and $e=2$ for odd $s$.

Put $c=-1/2+\pi z$, $X=\pi x$, $Z=\pi y$. Then

```math
X+Z=(N-4)z+\pi/2,\qquad XZ=kc .
```

In particular these symmetric functions are integral polynomials in $z$. Define

```math
U(T)=\pi^N F(T/\pi)=T^k(T-\pi)^2(T-\pi c)^4,\qquad
J(z)=\pi^B G(-1/2+\pi z)=\mathcal H_{X,Z}(U).
```

We evaluate the same symmetric divided difference at $X,Z$. Thus $J$ has integral coefficients. Its leading coefficient is $N^B[c^B]G=4^4(k+2)^{k-1}$, a unit, so every root $z$ is integral. The high coefficients of $U$ have the useful cancellation

```math
U(T)=T^N+N\big(-4z T^{N-1}+(1+8c+6c^2)T^{N-2}+\pi R(T,z)\big)
```

with $R$ integral. This uses $1+2c=2\pi z$. In the residue field $X+Z=-4z$, $XZ=3$ and $\Delta=(X-Z)^2=16z^2-12$.

### Roots off the discriminant

At a root of $J$ where $\Delta$ is a unit, $X,Z$ are units with distinct residues and belong to $K(\pi,z)$ by Hensel lifting. They satisfy $U(X)=U(Z)$. Thus $r=X/Z$ reduces to an $m$-th root of unity different from 1. It is also different from $-1$ because $m$ is odd. In particular $z$ is a unit.

In fact $v(r^N-1)=s$. To see this, write $U(T)/T^N=1+N R_1(T)$ for units $T$. The reduction of $R_1(X)-R_1(Z)$ is

```math
(X^{-1}-Z^{-1})\left(-4z-\frac32\,\frac{X+Z}{XZ}\right)
=-2z(X^{-1}-Z^{-1})\ne0 .
```

Taking the ratio of the two units proves the assertion. Let $\zeta$ be the lift of the residue of $r$ to an $m$-th root of unity in $K$. Then $w=r/\zeta-1$ has positive valuation and is a root of

```math
1-r^N+\sum_{j=1}^{N}\binom Nj W^j .
```

The negative slopes of the lower Newton polygon have horizontal lengths $p,p^2-p,\ldots,p^s-p^{s-1}$ and height drops one. Indeed $v\binom Nj=s-v_p(j)$ for $1\le j\le p^s$. The initial height is $s$ and the valuation stays nonnegative thereafter. Consequently the denominator of $v(w)$ is divisible by $p$. Since $p\nmid e$ this forces the degree of $z$ over $K(\pi)$ to be divisible by $p$. All such roots contribute multiples of $p$ to every factor degree.

### The two discriminant centers

The two simple nonzero residue roots of $\Delta$ lift to exact roots $z_0$ in $K(\pi)$. Use the local variable $V=z-z_0$ and put $M=(X+Z)/2$. Both $M$ and $\Delta/V$ have unit constant term. At $V=0$, the common point $X=Z$ is a unit. The derivative

```math
U'(T)=N T^{k-1}(T-\pi)(T-\pi c)^3(T-X)(T-Z)
```

gives $J(z_0)=-U'''(X)/12$ of valuation exactly $s$. For all other coefficients use $J\equiv\mathcal H_{X,Z}(T^N)\bmod N$ coefficientwise, together with the identity

```math
\mathcal H_{X,Z}(T^N)=
-\sum_{j=1}^{(N-1)/2}
\frac{2j}{2^{2j}}\binom{N}{2j+1}M^{N-2j-1}\Delta^{j-1}.
```

This follows by expanding at $M\pm(X-Z)/2$. For $h_i=(p^i-3)/2$ with $1\le i\le s$, the coefficient of $V^{h_i}$ has valuation $s-i$. Indeed the term with $2j+1=p^i$ has this valuation and contributes a unit times its scalar. All earlier terms have higher valuation and later terms have higher order in $V$. Between successive indices all coefficients have valuation at least the preceding height, by the same binomial formula.

Thus in **each** center the negative part of the polygon has vertices

```math
(0,s),\ (h_1,s-1),\ldots,(h_s,0).
```

By the Newton polygon theorem each segment of length $l$ and drop one gives exactly $l$ roots with $v(V)=1/l$. The first segment has length $t=(p-3)/2$ and the later segments have lengths $p^{i-1}(p-1)/2$ for $i\ge2$. For a segment of length $l$ the roots have valuation $1/l$ in $V$, so every factor over $K(\pi)$ takes a multiple of $l/\gcd(l,e)$ roots from it. In particular later segments contribute multiples of $p$.

For even $s$, each first segment is taken in full or omitted since $e=1$. For odd $s$ the involution of $K(\pi)/K$ sends $z=(c+1/2)/\pi$ to the negative of the corresponding coordinate of the conjugate $c$. In terms of the transformed roots the map is $z\mapsto-\sigma(z)$, extending $\sigma(\pi)=-\pi$. This exchanges the two centers, since $\sigma$ fixes the residue field, and preserves the distance to the corresponding center. Hence a rational factor takes the same number from the first segment at each center. The combined first contribution is therefore in $\lbrace 0,t,2t\rbrace$ in either case. This proves the stated congruence.

### The power of seven

Now $N=7^s$, so there are no roots off the centers since $m=1$. For $s\ge2$ the first contributions total 2 by reduction modulo 7, since $t=2$. The second length is 21, odd, so each second segment contributes either 0 or 21. All subsequent lengths are odd multiples of 49 and contribute multiples of 49. We obtain

```math
D_0\equiv 2,\ 23,\ 44\pmod{49}.
```

But $(7^s-1)/3\equiv 16\bmod49$, a contradiction. This leaves only $s=1$, or $k=1$, treated separately below. Thus for all odd $k>1$ the eliminant is irreducible, with the same permutation action on the squared values.

## Prime order and inertia at the order prime

Suppose $k=p\ge5$ is prime. We prove that an inertia generator at $p$ has a 6-cycle and, writing $t_0=(p-3)/2$, either a single $2t_0$-cycle if $t_0$ is odd or two $t_0$-cycles if $t_0$ is even. All ramification used here is tame.

Modulo $p$, the two points become 0 and $(c+2)/3$. Substitution into $G$ shows that its reduction is a nonzero scalar times $(c-1)^6(c+2)^{p-3}$. This can be computed over the rational function field and hence holds as a polynomial identity.

At $c\equiv1$, take $x\equiv0$, $y\equiv1$. Then $v_p(x)=1$ by the product, and $v_p(y-1)=v_p(y-c)=v_p(1-c)$ by $D(1),D(c)$. Thus $6v_p(1-c)=p$. The six roots here form a single inertia orbit because the denominator is six even over the maximal unramified extension.

For the other cluster let $K$ be the maximal unramified extension of $\mathbb Q_p$, $\pi^2=p$, and set $c=-2+\pi z$. The points $x,y$ are $\pi X,\pi Z$ where the scaled quadratic has integral coefficients over $K(\pi)$ and unit leading coefficient. Write $\Delta(z)=(X-Z)^2$. Explicitly

```math
N^2\Delta(z)=(2z-\pi+\pi^2z)^2-4(\pi^2+6)(-2+\pi z).
```

Modulo $\pi$ this has two distinct nonzero roots since $p\ge5$. The following polynomial identity in the valuation ring of $K(\pi)$ controls the lift.

```math
\pi^{-(p-3)}G(-2+\pi z)=c^4 \Delta(z)^{t_0}+\pi^2 E(z),\qquad E\ \text{integral}.
```

Indeed the term $c^4 t^p$ in $F$ contributes $c^4\mathcal H(t^p)$ in the scaled variables after division by $\pi^{p-3}$. Modulo $p$ the latter operator on the monomial is $(X-Z)^{p-3}$ by Frobenius. The coefficient of $t^{p+1}$ in $F$ is $-2c^3(c+2)$, divisible by $\pi$. Homogeneity supplies one more $\pi$ for that term, and at least two for all higher terms.

At either root $z_0$ of $\Delta$ lifted by Hensel, the left side has $\pi$-valuation exactly two. In fact the double point $x=y$ has $\pi$-valuation one by $xy=pc/N$. From $F'(t)=t^{p-1}(t-1)(t-c)^3D(t)$ we get

```math
G(c)=-F'''(x)/12=-N x^{p-1}(x-1)(x-c)^3/6 .
```

It follows that $E(z_0)$ is a unit. Translate $z=z_0+u$ and put $u=\pi^{2/t_0}v$, then divide the scaled identity by $\pi^2$. Its reduction is a nonzero constant times $v^{t_0}$ plus a nonzero constant. It has $t_0$ distinct nonzero roots in the algebraically closed residue field. Hensel lifting therefore gives exactly $t_0$ roots near each center, accounting for all $p-3$ roots. Each has degree $t_0/\gcd(t_0,2)$ over $K(\pi)$, at least this by the valuation of $u$ and at most this by the field used in lifting. Further $K(c)$ contains $\pi$, since $(c+2)^2/p$ is a unit with a square root there by Hensel. Thus the inertia orbit sizes are twice these degrees. The two clusters and the 6-cycle all split in tame extensions. Tame inertia acts cyclically, proving the cycle assertion.

## Completing the group argument

The cycles on the $p-3$ points have lengths prime to 3. Raising the inertia generator to $p-3$ therefore leaves exactly two 3-cycles on the six points. To conclude we use the group argument below.

**A small support argument.** Every orbit of a point stabilizer off its fixed point has size at least $b$. This follows at the unique 2-adic unit from the decomposition group and the denominator argument, then everywhere by transitivity. Let $S$ be the support of the product of the two 3-cycles. Fix a point $u\in S$ and take a uniform element of its stabilizer. The expected number of the other five points sent into $S$ is at most $25/b$. For $b>25$ some translate intersects $S$ exactly at $u$. The commutator of the two conjugate permutations is then a single 3-cycle, as is seen by following the common point and its images.

For $b\le25$ the following table gives the degrees of square-free reductions. In each line a power of Frobenius leaves either a single transposition or a single 3-cycle, by taking the least common multiple of the other lengths.

| $p$ | Reduction prime | Degrees |
|---|---|---|
| 5 | 41 | 1, 3, 4 |
| 7 | 17 | 1, 1, 3, 5 |
| 11 | 23 | 1, 2, 11 |
| 13 | 37 | 1, 2, 13 |
| 17 | 5 | 3, 17 |
| 19 | 37 | 1, 3, 4, 14 |
| 23 | 67 | 2, 3, 21 |
| 31 | 41 | 2, 5, 27 |
| 37 | 47 | 1, 3, 10, 26 |
| 43 | 17 | 1, 2, 3, 5, 7, 28 |
| 61 | 11 | 3, 5, 22, 34 |
| 67 | 137 | 2, 3, 4, 61 |
| 73 | 41 | 1, 2, 11, 21, 41 |

A primitive group containing a transposition or a 3-cycle contains the alternating group. For the transposition, the graph of supports of its conjugates is connected by primitivity and the edge swaps generate the symmetric group. For a 3-cycle use the connected hypergraph of supports of its conjugates. A connected collection of triples generates the alternating group on its union. Starting with one triple, enlarge a covered set by a triple meeting it. If just one point is new, conjugating by the alternating group on the old set and taking inverses supplies every triple containing the new point and two old points. If two are new, conjugate the triple to replace its one old point by another old point. Composing one of these cycles with the inverse of the other gives a triple with two old points and one new one, reducing to the preceding step.

Finally an odd permutation always occurs. If $p\equiv3\bmod4$, $t_0$ is even, and the inertia permutation has three cycles of even length. If $p\equiv1\bmod4$ use complex conjugation. There are exactly two real solutions. For real $c$ the two points $x<y$ lie in the open gaps among $0,1,c$ by Rolle's theorem. If $c<0$ the levels have opposite signs. On either interval $0<c<1$ or $1<c$, the two levels are positive and

```math
\frac{d}{dc}\log\frac{F(x)}{F(y)}
=-\frac4{x-c}+\frac4{y-c}
=\frac{4(x-y)}{(x-c)(y-c)}
```

has fixed nonzero sign. There is at most one root on each interval. The extremal solution gives at least one real root and the total degree is even, so there are exactly two. Complex conjugation then has $(p+1)/2$ transpositions, odd for $p\equiv1\bmod4$.

For $p=3$ irreducibility and double transitivity were already proved. Modulo 13 the factor degrees are $1,2,3$ with no repeated roots, so a power of Frobenius gives a transposition. Its conjugates generate the full symmetric group by double transitivity.

## Checks and scope

For $k=1$ direct division gives the factors $4c^2-3c+1$ and $16c^2-68c+25$. The corresponding values of $Y$ are $(576c+64)/2401$ and $(27648c+22896)/300125$ respectively, by reduction in these quadratic fields. Only the latter factor has a root in $(0,1)$.

The computation in [the exact script](../numerics/check_width_three.py) uses the original division by $D^2$, building the remainder by multiplication by the linear factors and reduction. This is independent of the local argument. It verifies the quadratic case, the stated modular checks and the factor degrees at every odd $k$ through 101. Apart from $k=1$ every case tested is irreducible. The small modular checks can also be reproduced using gcds against $X^{\ell^j}-X$ at the listed reduction prime $\ell$. For square-free reduction the gcd degree is the sum of the factor degrees dividing $j$, counted once per factor.

Subtractable and Lean checked the two substitutions into $D$, the scaled discriminant expansion and the real algebra of the two valuation cases. The valuation, inertia and group arguments are by hand. Literature searched included plane trees with few nonleaf vertices, Shabat polynomials, Galois orbits and local ramification. Related local methods occur in [Kochetkov, On arithmetic of plane trees](https://arxiv.org/abs/1711.03393) and [Zapponi, Galois action on diameter four trees](https://arxiv.org/abs/math/0108031).
