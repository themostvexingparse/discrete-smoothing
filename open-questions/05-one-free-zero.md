# One free zero at widths one and two

Consider class 1 at width $n=1$ or class 2 at width $n=2$. Write $h=2,4$ respectively. In both cases $m=1$, $e=0$, $Q=t-c$, and the order $k$ is a positive integer. This note treats the full complex system, including the passage to the squared constant. All proofs are by hand, with elementary checks described at the end.

## Results

There are $k+h-2$ distinct squared values, one per solution. The factor degrees over $\mathbb Q$ are as follows. The last column is the degree of the squared sharp constant. Throughout the table $h=2$ means class 1 at $n=1$, and $h=4$ means class 2 at $n=2$.

| Case | Factor degrees | Sharp degree |
|---|---|---|
| $k$ odd, either class | $k+h-2$ | $k+h-2$ |
| $h=4$, $k=2a$ with $a$ odd | $a,\ a+2$ | $a$ |
| $h=2$, $k=2a$ | $a-1,\ a+1$ subject to the tests below | $a+1$ under the test for $R$ |
| $h=4$, $k=4a$ | $a-1,\ a+1,\ 2(a+1)$ subject to the tests below | $a+1$ under the test for $R$ |

Omit degrees zero. In the last two rows the displayed degrees always give rational factors, with explicit polynomials below. They are the irreducible degrees for a set of $a$ of natural density one. In particular, when $a+1$ is an odd prime all the indicated factors are irreducible. For odd prime $k$ the Galois groups of the eliminant and of the minimal polynomial of the squared sharp constant are $S_k$ in class 1 at width one and $S_{k+2}$ in class 2 at width two. The general Galois groups remain open.

This proves the orbit prediction of [the marked tree note](03-marked-trees.md) at width one for all odd orders and a density-one set of even orders. For odd $k>1$ the tuple is constant. For $k=2a$ with $a\ge2$, the arm of length three can occupy any of the $2a$ places. Its position gives $G=2$, $d=1$ and two possible marked leaf counts, $a+1$ or $a-1$, with respective multiplicities $a+1$ and $a-1$.

## A separating value

Write $N=k+h$, $x=kc/N$, $w=1-1/c$. The free critical point of $F=t^k(t-c)^h$ is $x$. The equation $H(1)=0$ is exactly $F(1)=F(x)$ after removing the double solution $x=1$, since $D=N(t-x)$ and the remainder is $F(x)$. Equivalently

```math
h^h x^N=(Nx-k)^h,\qquad x\ne1.
```

Indeed 1 is a double root by differentiation. The other roots are simple by Proposition 5.1 of the paper, or by logarithmic differentiation. Neither 0 nor $k/N$ solves this equation. In the new variable

```math
w^h(1-w)^k=\frac{h^h k^k}{N^N},\qquad
Y=4^k F(1)/Q(0)^h=4^k w^h .
```

Suppose two distinct solutions give the same $Y$. Then $w'=\eta w$ and $1-w'=\zeta(1-w)$ for roots of unity with $\eta^h=\zeta^k=1$. Neither is 1, and $\eta\ne\zeta$. Thus

```math
w=\frac{1-\zeta}{\eta-\zeta},\qquad 1-w=\frac{\eta-1}{\eta-\zeta}.
```

If an odd prime $p$ divides $N$, it divides neither $h$ nor $k$. All the roots of unity involved have order prime to $p$, so distinct ones remain distinct on reduction at a prime above $p$. The left side of the equation for $w$ is a unit there while the right has negative valuation. If $N$ is a power of two, then $v_2(k)=v_2(h)<v_2(N)$, normalizing $v_2(2)=1$. The right side has valuation at most $-N$. Yet $v_2(\eta-\zeta)\le1$. Indeed for a nontrivial root of unity $\omega$, $1-\omega$ is a unit at 2 if its order has nontrivial odd part, and otherwise divides 2 by the difference of powers identity. Also $v_2(\eta-1)>0$. Thus $v_2(w)\ge-1$ and $v_2(1-w)>-1$, again impossible.

Consequently $Y$ and $x$ have the same stabilizer under the absolute Galois group. Each generates the other's number field. Any equivariant bijection of the lists of roots below likewise preserves orbits, degrees and splitting fields.

## Odd orders

For odd $k$ put

```math
f(z)=\frac{h z^{k+h}-(k+h)z^h+k}{(z-1)^2}.
```

The substitution $x=z^h$ identifies its roots with the required ones. Given $x$, choose an $h$-th root $z$ and adjust it by an $h$-th root of unity until $h z^N=Nx-k$. There is exactly one choice since $\gcd(N,h)=1$. The excluded solution corresponds to $z=1$.

For $h=2$ the reciprocal of $f$ is Eisenstein at 2, since $f$ reduces to 1 modulo 2 and its leading coefficient is 2.

For $h=4$, $f$ reduces to $(z+1)^2$ modulo 2 and has leading coefficient 4. When $k=1$, $f(z+1)$ is Eisenstein at 5. For odd $k\ge3$ the lower Newton polygon over $\mathbb Q_2$ has a horizontal segment of length two followed by one of length $k$ and slope $2/k$. Indeed the coefficients above index two are divisible by 4, as seen by dividing the leading monomial by $(z-1)^2$ from the top. Since $k$ is odd the latter segment belongs to a single irreducible local factor. If reducible over $\mathbb Q$, there is a nonconstant integral factor of degree at most two comprising only 2-adic units. It can be taken monic. Its leading coefficient divides 4 by Gauss's lemma and must be odd since the constant term of $f$ is odd.

For a root of modulus at least one the equation gives $|z|^k\le 1+k/2<(7/5)^k$ for $k\ge3$, the last inequality by induction. Thus such a small monic factor has absolute constant term strictly below 2, hence 1. There are no roots of modulus one. Indeed equality in $|Nz^h-k|\ge N-k$ there forces $z^h=1$, then $z^N=1$ and $z=1$, removed. A real quadratic with nonreal roots and constant term 1 would have roots of modulus one. A quadratic with both roots real is also impossible. The numerator of $f$ has derivative $hN z^{h-1}(z^k-1)$, so it increases on the negative ray and has its only positive zero at the minimum 1. Thus $f$ has only one real zero. This proves irreducibility.

For the group assertion take $h=2$ and $k=p$ an odd prime. Modulo $p$ the polynomial $f$ becomes $2z^2(z-1)^{p-2}$. At zero and one its values are $p$ and $p(p+2)$ respectively. Hensel separation into the two coprime clusters therefore gives local factors Eisenstein after the indicated translations, of degrees 2 and $p-2$. Both are tame and totally ramified. A generator of tame inertia acts as a 2-cycle and a disjoint $(p-2)$-cycle, since inertia is transitive on each cluster and wild inertia acts trivially. Raising to the odd power $p-2$ gives a transposition. A transitive group of prime degree containing a transposition is symmetric. In fact the graph of its conjugate transpositions has equal-sized components by transitivity, so it is connected, and edge transpositions generate the symmetric group.

## Prime order for class 2 at width two

For $h=4$ and every odd prime $k=p$, the Galois group of the eliminant and of the minimal polynomial of the squared sharp constant is $S_{p+2}$.

By the odd-order argument we have transitivity and a local factor of degree $p$ at 2, with just two roots left over. The order of a decomposition group is therefore divisible by $p$, and Cauchy's theorem supplies a $p$-cycle. The action of the whole group is doubly transitive. Indeed it is primitive since a proper block system has both block size and number of blocks at most $(p+2)/2<p$ and cannot admit this cycle. The stabilizer of one fixed point of the cycle is transitive on the $p$ moving points. If it is not transitive on all other points, it fixes the second fixed point as well. Then the two stabilizers agree by equality of their orders. Equality of stabilizers defines a group-invariant equivalence relation, hence in this case all stabilizers agree by primitivity. This is impossible for the given cycle.

Modulo $p$ the polynomial $f$ becomes $4z^4(z-1)^{p-2}$. Its values at 0 and 1 are $p$ and $2p(p+4)$. The two Hensel factors are therefore Eisenstein at their respective centers. The tame inertia cycles have lengths 4 and $p-2$, so raising a generator to the power $p-2$ gives a 4-cycle.

If $p\ge11$, fix one point of its support. Under a uniformly chosen element of the point stabilizer, the expected number of the other three support points sent into the support is $9/(p+1)<1$. Thus a conjugate 4-cycle meets this one at exactly one point of their supports. Their commutator is a 3-cycle. A primitive group containing a 3-cycle contains the alternating group by Jordan's theorem, and the 4-cycle is odd. For $p=3,5,7$ there are square-free reductions of the original quotient polynomial at 17, 17 and 29 with degrees $(2,3)$, $(2,5)$ and $(1,2,3,3)$ respectively. The cycle types in these unramified cases agree with those obtained from $f$ because the correspondence between roots respects Galois conjugation. In each case a power of Frobenius is a transposition and the group is symmetric by double transitivity.

## Class 2 with twice an odd order

Let $h=4$, $k=2a$ with $a$ odd, and $M=a+2$. The equation splits as

```math
4x^M=\pm(Mx-a)^2 .
```

Remove the double root 1 on the plus side. This side is exactly the odd-order $h=2$ equation above, of irreducible degree $a$. It contains the extremal solution since $0<c<1$ there and $x>0$. On the minus side put $x=-z^2$, choosing the sign of the square root uniquely to give

```math
2z^{a+2}-(a+2)z^2-a=0 .
```

For $a=1,3,5$ translation to the point $-1$ is Eisenstein at $a+2$, by the binomial theorem and the value $-2(a+2)$ there. For odd $a\ge7$ the 2-adic segments again have lengths 2 and $a$, slopes 0 and $1/a$. A proper complementary factor would be monic integral of degree at most two. The bound is now $|z|^a\le a+1<(7/5)^a$ for $|z|\ge1$, again by induction. Modulus one would require $z^2=-1$ and $z^{a+2}=-1$, incompatible for odd $a$. There is only one real root, since the polynomial is negative on the negative ray and decreases then increases on the positive one. The same constant term argument proves irreducibility.

## Orders divisible by h

Write $k=ha$, $M=a+1$. Now $(Mx-a)^h=x^{hM}$. For $\xi^h=1$ use

```math
P_\xi(x)=\xi x^M-Mx+a .
```

These factors have no common root. Remove $(x-1)^2$ from $P_1$ to give $S$. The monic associate of $P_{-1}$ is $R=x^M+Mx-a$. For $h=4$ include $P_iP_{-i}$ as well. They give exactly the degrees in the table. The extremal root belongs to $R$ because $Mx-a=a(c-1)<0$.

The reciprocal of $S$ is the derivative of $1+x+\cdots+x^a$. By [Borisov, Filaseta, Lam and Trifonov, Theorem 1](https://doi.org/10.4064/aa-90-2-121-153) it is irreducible for all but $O_\epsilon(T^{1/3+\epsilon})$ indices $a\le T$, for every $\epsilon>0$. For odd prime $M$, $S(x+1)$ is Eisenstein at $M$ by the binomial expansion. We do not assume the general derivative conjecture.

Here is a separate test for the other factors. Write $\rho(n)$ for the product of the odd primes dividing $n$ times the full 2-part of $n$, with $\rho(1)=1$. Put $V=M/\rho(M)$. If

```math
4\rho(a)>V^2 ,
```

then $R$ and, when present, $P_iP_{-i}$ are irreducible over $\mathbb Q$. More generally it suffices that there be no integer $0<t<V$ with $\rho(a)\mid t(V-t)$.

### Proof of the test

Work over $\mathbb Q$ for $\xi=-1$ and over $\mathbb Q(i)$ for $\xi=i$. It suffices to prove $P_\xi$ irreducible over the indicated field. For the last pair, complex conjugation interchanges the two disjoint root sets, so this gives irreducibility of their product over $\mathbb Q$.

Let $D$ be the degree of a nonconstant proper factor. We show

```math
\rho(M)\mid D,\qquad \rho(a)\mid D(D-1).
```

The proof uses the cluster method also used for the related polynomials of [Borisov, §2–3](https://doi.org/10.4064/aa-84-2-109-128). At each rational prime considered take a completion at a prime above it and then a finite unramified extension large enough to split the reduction into linear factors. The degree of any global factor is still the sum of the degrees it takes from these local clusters.

First take an odd $p$ dividing $M$ or $a$. Denote the divisible one by $n=p^s u$, $p\nmid u$. Use valuation $v(p)=1$, valid with integral value group because these fields are unramified at odd primes. The nonzero roots in the reduction are the residues of roots of unity $\alpha$ satisfying $\xi\alpha^n=1$, with distinct residues chosen once each. Indeed raising to $p^s$ is invertible on roots of unity of order prime to $p$, and the remaining $u$-th root extraction is separable after reduction. Each cluster has size $p^s$. None of these residues equals 1. For $n=a$ there is additionally a single simple zero at 0.

In $P_\xi(\alpha+Z)$ the constant has valuation $s$, being $n(1-\alpha)$. The linear coefficient has valuation at least $s$ and vanishes for $n=a$. For $2\le j\le p^s$, the valuation of the coefficient is

```math
\begin{cases}
s-v_p(j) & n=M,\\
s-v_p(j)-v_p(j-1) & n=a.
\end{cases}
```

This follows by expanding $\binom{n}{j}=(n/j)\binom{n-1}{j-1}$ or $\binom{n+1}{j}=n(n+1)\binom{n-1}{j-2}/(j(j-1))$. The indicated lower binomial coefficients are units since $n-1\equiv-1\bmod p^s$, or directly by reducing $(1+Z)^{n-1}$ modulo $p$ through degree $p^s-1$. The negative-slope polygon therefore joins $(0,s)$ to $(p,s-1)$ and then the successive $(p^j,s-j)$ for $2\le j\le s$. Between consecutive listed abscissas the valuation is at least the left height. Each segment drops by one with horizontal length divisible by $p$. By the Newton polygon theorem the corresponding root valuations have denominator divisible by $p$. A local factor takes a multiple of $p$ roots from each such segment, since the roots of an irreducible local polynomial have common valuation and integral total valuation. This gives $p\mid D$ if $p\mid M$, and $D\equiv0$ or $1\bmod p$ if $p\mid a$.

For 2 write the even one as $n=2^s u$ with $u$ odd. The nonzero clusters have centers $\alpha$ with $\alpha^u=1$ and size $2^s$, since $\xi$ reduces to 1. Again there is one extra simple zero at 0 only for $n=a$. At the center the values are

```math
P_\xi(\alpha)=
\begin{cases}
\xi-1+M(1-\alpha)& n=M,\\
(\xi-1)\alpha+a(1-\alpha)& n=a .
\end{cases}
```

Both have uniformizer valuation exactly one. For $\xi=i$ use $1-i$ and the fact that 2 has valuation two. For $\xi=-1$ this is immediate when $s>1$. When $s=1$, divide by 2 and reduce, getting the nonzero residue of $\alpha$ in the first case and 1 in the second. Thus in the translated polynomial the first unit coefficient is at index $2^s$ and the constant has valuation one. Each cluster is a single Eisenstein segment and every factor takes a multiple of $2^s$ roots from the nonzero clusters. This proves both divisibilities.

Now put $D=t\rho(M)$ with $0<t<V$. Since $M\equiv1\bmod\rho(a)$, multiplying $D(D-1)$ by $V^2$ gives $t(t-V)$ modulo $\rho(a)$. This proves the test.

### Density

The test succeeds for a density-one set. In fact with $J(n)=n/\rho(n)$ one has $\sum_{n\le T}\sqrt{J(n)}=O(T)$. Write $\sqrt{J(n)}=\sum_{d\mid n}g(d)$ with $g$ multiplicative. Then $g(p)=0$ and $0\le g(p^j)\le p^{(j-1)/2}$ for $j\ge2$ by taking consecutive differences. Summing over $n\le T$ gives at most $T\sum_{d\ge1}g(d)/d$, where the series is bounded by

```math
\prod_p \left(1+\sum_{j\ge2}p^{(j-1)/2-j}\right)<\infty .
```

Failure of the strict inequality requires $J(a+1)^2J(a)\ge4a$. On $T/2<a\le T$ at least one of the two $J$ values is then at least $T^{1/3}$, which gives $O(T^{5/6})$ exceptions. Summing dyadic intervals and using the cited result for $S$ proves the density assertion.

## Checks and references

The computation in [the exact script](../numerics/check_one_root.py) divides the original $F$ by $D^2$ term by term and evaluates the quotient at 1. It also transforms the resulting polynomial to the scaled squared values by reciprocal translation and repeated squaring. For both $h=2,4$ and $1\le k\le60$, all factors are simple and the two lists of factor degrees agree with the table, with no extra splitting in this range. For each odd prime $k\le59$ in class 1 it finds a square-free reduction with one quadratic factor and all other degrees odd. This gives a transposition by a power of Frobenius, independently of the ramified-prime argument.

Subtractable and Lean checked the real algebra in the equality case of the modulus bound and the base inequalities and induction steps for the estimates with $7/5$. They did not check the number theory. The literature search covered abc-polynomials, derivatives of geometric sums and Galois groups of trinomials. The odd-order polynomials above are Borisov's abc-polynomials with parameters $(k+h,h,k)$. In particular the large-order irreducibility results there overlap with the odd-order conclusions here. The elementary Newton argument gives the small orders as well. No novelty claim is made for the classical ingredients.
