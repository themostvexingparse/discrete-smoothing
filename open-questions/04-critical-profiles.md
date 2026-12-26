# Rational factors from critical values of polynomial roots

The paper counts the complex solutions of the division system. Here we count the solutions in certain Galois-invariant subsets. The method uses the minimal factorization formula of Goulden and Jackson. In class 2 it gives a substantially smaller degree bound at every even order, with an exact factorization and Galois groups **in the subset containing the extremizer** at order four.

## Setup

Use the paper's notation. Thus $k\ge1$, $n\ge0$, $(m,h,e)=(n,2,0)$ in class 1 and $(\lfloor n/2\rfloor,4,n\bmod 2)$ in class 2. Write

```math
N=k+2n,\quad d=m+e,\quad
F=t^k(t-1)^{2e}Q^h,\quad
F-L=D^2 H,\quad Y(Q)=4^k L/Q(0)^h .
```

Here $Q$ is monic of degree $m$, $D$ is the reduced derivative from the paper, and $H(1)=0$ if $e=0$. For $m=0$ take the paper's $L_{\ast}$ and the same reduced derivative formula. In particular $D=k$ for $m=e=0$. The squared sharp constant equals $Y(Q_{\ast})$ for the unique solution whose free zeros all lie in $(0,1)$.

The complex count in Proposition 5.1 of the paper gives a finite reduced set of $B=\binom{N-d-1}{m}$ solutions over $\overline{\mathbb Q}$. In particular $L\ne0$, the zeros of $Q$ are simple and away from 0 and 1, the $d$ zeros of $D$ are simple with $F=L$ there, and $H$ has simple zeros disjoint from those of $D$. The same facts for $m=0$ follow directly. For a rational linear form separating the solutions, each invariant subset contributes a rational factor of its characteristic polynomial of degree the size of the subset. For the product of $X-Y(Q)$ the same assertion holds with multiplicities. We do not assume that $Y$ separates the solutions.

## The count

Take any positive divisor $r$ of $\gcd(k,h,2e)$, and put

```math
b=N/r,\qquad A=t^{k/r}(t-1)^{2e/r}Q^{h/r}.
```

Normalize $P=A/\lambda$, with $\lambda=A(1)$ if $e=0$ and $\lambda^r=L$ if $e=1$. In the latter case retain the choice of $\lambda$ temporarily. Thus $P^r=F/L$. For each $r$-th root of unity $\zeta$, let $u_\zeta$ count the roots of $D$ where $P=\zeta$. Call this list the profile. Its entries are nonnegative and sum to $d$.

**Theorem.** For a fixed ordered profile the number of solutions, including the choice when $e=1$, is zero if any $2u_\zeta>b$ or if $e=0$ and $2u_1=b$. Otherwise it is

```math
W(u)=b^{r-1}\frac{d!}{m!}
\prod_{\zeta^r=1}\frac{(b-u_\zeta-1)!}{u_\zeta!\,(b-2u_\zeta)!}
\begin{cases}
 b-2u_1 & e=0,\\
 1 & e=1 .
\end{cases}
```

The following rules give disjoint invariant subsets and their sizes.

* For $e=0$ and $r=1,2$ each ordered profile is invariant. For $e=0$ and $r=4$ identify the two profiles interchanging $i$ and $-i$. Use $W$ if the two entries agree and $2W$ otherwise. In the latter case every solution field contains $\mathbb Q(i)$.
* For $e=1$ and $r=2$ use the unordered pair of entries. Its size is $W$ for unequal entries and $W/2$ for equal entries. For $r=1$ no correction is needed.

These subsets need not be single orbits.

**Proof.** Away from the zeros of $P$, its critical points are exactly the simple zeros of $D$, by differentiating $P^r$. The polynomial $P$ gives a degree $b$ cover with one point over infinity. The fiber over zero has one distinguished point of degree $k/r$, $m$ ordinary points of degree $h/r$, and for $e=1$ a second distinguished point of degree $2/r$. Over $\zeta$ there are $u_\zeta$ points of degree two and $b-2u_\zeta$ simple points. For $e=0$ distinguish one simple point over 1. These conditions give the stated impossibilities.

Conversely, consider covers with these fibers, no additional branching, and a single point over infinity. Their source has genus zero by Riemann–Hurwitz. Put the two distinguished finite points at $t=0,1$ respectively, and the pole at infinity. These conditions determine the coordinate uniquely. The normalized polynomial is then $P=A/\lambda$ with $Q$ monic and $\lambda$ the reciprocal leading coefficient. Set $L=\lambda^r$. The finite ramification away from the zero fiber gives $D^2\mid F-L$ by differentiation, and the marked simple point for $e=0$ gives $H(1)=0$. Thus the division system holds. This argument also covers degree-one maps and unramified listed values.

For completeness, use positively oriented loops around the $r+1$ finite values in a fixed order. By the Riemann existence theorem the covers correspond to tuples of permutations with the given cycle types and product a full cycle, modulo simultaneous relabeling. The full cycle already implies transitivity. Fixing the product to be one specific full cycle leaves the cyclic centralizer of order $b$. For a finite fiber $j$ with $\ell_j$ cycles and $m_{j,s}$ cycles of length $s$, the total finite defect is

```math
\sum_j (b-\ell_j)=b-(1+d)+\sum_\zeta u_\zeta=b-1 .
```

Hence the [Goulden–Jackson formula, Theorem 3.2](https://doi.org/10.1016/S0195-6698(05)80015-0) for minimal factorizations gives the number of labeled tuples with that fixed product as

```math
b^r\prod_j\frac{(\ell_j-1)!}{\prod_s m_{j,s}!}.
```

Marking the specified cycles of the zero fiber cancels the corresponding multiplicities successively, even when some degrees coincide. For instance, if $k/r=h/r$, the first mark has at least $m+1$ possible cycles, and the multiplicity factorial drops by exactly the number of choices. Thus the factorial ratio for the zero fiber becomes $d!/m!$. Marking the simple point over 1 when required contributes $b-2u_1$. The centralizer acts freely after marking. A stabilizer gives an automorphism of the cover fixing both specified finite points and the pole, hence the identity. Dividing by $b$ gives the formula.

When $e=0$, $P$ is defined over the field of $Q$. Only conjugation of the fourth roots can permute entries. If the two nonreal counts differ, the sum of $P$ over the zeros of $D$ has nonzero imaginary part and is a Gaussian integer in the field of $Q$, which therefore contains $i$. When $e=1$ only $r=1,2$ occur. For $r=2$ changing the choice of $\lambda$ interchanges the entries, so a given ordered pair counts every solution once if they differ and twice if they agree. This proves the rules. For $r=1$ the formula reduces to $B$.

In class 1 with $r=2$ the profile counts bivalent white vertices by their image under the two-edge path quotient. If $G=2$ in [the marked tree calculation](03-marked-trees.md), its marked leaf count is $s=b-2u_1$.

## Class 2 at even order

Let $k=2a$ and take $r=2$. Use the subset $U$ with all $d$ critical points over $+1$ if $e=0$, or all over one value if $e=1$. For $e=1$ this is the unordered profile $(m+1,0)$. The extremal solution lies in $U$. On the open interval where the peaks occur, $A=t^a(t-1)^eQ^2$ has the same sign at each peak and, for $e=0$, at the endpoint 1. Thus the orbit of $Q_{\ast}$ lies in $U$ and $Y(Q_{\ast})$ belongs to its coefficient field. Inserting $b=a+2m+e$ in the theorem gives

```math
[\mathbb Q(C_{2a,n,2}^2):\mathbb Q]
\ \le\ |U|=\binom{a+m-1}{m}.
```

For $a=1$ the degree is one. When $e=0$, $U$ is exactly the class 1 solution set at $(a,m)$ with the same monic $Q$. Indeed $A=t^a Q^2$ and the reduced derivative is $D/2$, so the constant remainder and marked simple point conditions are precisely those of that system. Conversely squaring preserves these conditions since the level is nonzero. On this subset $Y$ is the square of the corresponding class 1 value $Y$.

## Order four in class 2

For $k=4$ put $b=n+2$. The orbits in $U$ correspond to the odd divisors $s$ of $b$ with $s<b$. The orbit for $s$ has size $\varphi(2b/s)/2$ and splitting group $(\mathbb Z/(2b/s))^\times/\lbrace \pm1\rbrace$. On this subset $Y$ separates the solutions. In particular the squared sharp constant has the degree and group for $s=1$.

To see this, choose the sign of $P$ so that all the critical points counted by $D$ map to 1. For $e=0$ the normalization already has this sign. The polynomial $P$ has all finite ramification simple over 0 and 1, hence its tree is a path. Equivalently it is an affine change of the Chebyshev polynomial with the target scaled to $[0,1]$ by the plane-tree correspondence. The point $t=1$ is an endpoint over $1-e$ and $t=0$ is a bivalent vertex over 0. By reflecting the source path to put the chosen endpoint at 1 we get

```math
P(t)=\frac{1+(-1)^e T_b(c+(1-c)t)}2,\qquad
c=-\cos(\ell\pi/b),\qquad 1\le\ell<b,\quad \ell\ \text{odd}.
```

Indeed the internal nodes are at $\cos(j\pi/b)$ with $1\le j<b$, and $(-1)^{j+e}=-1$ selects $j=b-\ell$. Conversely each such choice gives the specified zeros, branch values and markings, hence a solution. The residual monic square root giving $Q$ belongs to $\mathbb Q(c)[t]$ by coefficient comparison.

The Chebyshev equation at $c$ gives $[t^2]P=b^2(1-c)/(4(1+c))$. Therefore

```math
Y(Q)=\left(\frac{16}{[t^2]P}\right)^2
=\left(\frac{64(1+c)}{b^2(1-c)}\right)^2 .
```

This is strictly increasing on the real interval $(-1,1)$ and distinguishes all possible $c$. The solution and $Y$ thus both generate $\mathbb Q(c)$, since every conjugate of $c$ occurs on this list. Indeed $\exp(\pi i\ell/b)$ has order $2b/s$ for $s=\gcd(\ell,b)$, and primitive roots of that order give exactly this part of the list up to inversion. The maximal real cyclotomic subfields give the stated groups and degrees. The point $-1$ cannot serve as the center since $T_b(-1)=(-1)^e$ would give $P(0)=1$. The extremal solution has the leftmost $c$ since precisely then every other internal zero of $P$ lies strictly to its right, i.e. all the free zeros are in $(0,1)$. This is $\ell=1$, also when $m=0$.

## Tests and scope

The proof is by hand. The test in [the exact script](../numerics/check_profiles.py) starts from polynomial division in the paper. It sums powers of $A$ over the zeros of $D$ by reducing $A^jD'$ modulo $D$ and reading the coefficient of $1/t$ after dividing the remainder by $D$. For a square the normalized trace is the difference of the counts, squared when the sign is undetermined. For a fourth power the traces of $P,P^2,P^3$ give the difference of the two pair totals, the difference of the real counts and the squared difference of the nonreal counts. These invariants recover just the indicated profiles up to the prescribed interchange. Gröbner bases compute each quotient dimension independently. The dimensions add to the dimension before imposing the trace conditions.

All 20 square cases and four fourth-power cases in the script match. At $(k,n,j)=(4,4,2)$ the square gives sizes $9,24,3$, and the fourth power splits $24$ into $18+6$. At $(4,5,2)$ the square gives $42+3$. The order-four extremal formula agrees with [Gaitán, Garzón and Madrid, Theorem 1.4](https://arxiv.org/html/2604.25074), which gives the sharp constant.

The literature checked included minimal factorizations, cacti, plane trees and Galois orbits, and discrete smoothing. The enumeration formula is classical. For the plane-tree correspondence see [Lando and Zvonkin, *Graphs on Surfaces and Their Applications*, §2.2](https://doi.org/10.1007/978-3-540-38361-1). The calculation above applies these results to the marked division system. It leaves open the individual orbits inside the general profile subsets.
