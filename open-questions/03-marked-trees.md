# Marked trees and rational factors in class 1

A plane tree records a complex solution of the class 1 system. The marked vertex and leaf give arithmetic information beyond the existence of a path quotient. We count rational factors of the eliminant, bound the algebraic degree of the squared sharp constant, and determine all orbits and Galois groups at order two.

## Which polynomial is being factored?

Fix $k\ge1$, $n\ge0$. For a complex solution of the paper's division system write

```math
N=k+2n,\qquad F=t^kQ^2,\quad D=kQ+2tQ',\quad
F-L=D^2H,\quad H(1)=0,\quad \Phi=F/L .
```

For $n=0$ use $Q=1$, $L=1$. By the complex solution count the $B=\binom{n+k-1}{n}$ solutions are distinct and algebraic, $L=F(1)\ne0$, and the roots of $Q,D,H$ are simple and mutually disjoint, away from zero. Denote the field of the coefficients of $Q$ by $K_Q$.

A rational linear form in those coefficients which separates the solutions gives a degree $B$ eliminant by taking the product of $X$ minus the form over all solutions. Such forms exist since a finite union of proper hyperplanes cannot cover all rational vectors. The irreducible factor degrees are exactly the orbit sizes under the absolute Galois group. The squared-value polynomial instead uses

```math
Y(Q)=4^k L/Q(0)^2 .
```

It too factors over the invariant subsets below, counting any repetitions. For the extremal solution $Q_*$, $Y(Q_*)=C_{k,n,1}^2$. We show that $Y$ separates all solutions when $k=2$.

## Reading the tree

Since $F'=t^{k-1}QD$, all finite critical values of $\Phi$ lie in $\{0,1\}$. The [plane-tree correspondence of Shabat, as in Lando and Zvonkin, §2.2](https://www-users.cse.umn.edu/~reiner/Classes/Math8680Fall2014Papers/LandoZvonkin.pdf), identifies the cover with the plane tree $\Phi^{-1}([0,1])$. Black vertices lie over 0 and white ones over 1. A vertex has valency equal to its local degree. The black center at $t=0$ has valency $k$. There are $n$ other black vertices and $n$ white vertices of valency two, and $k$ white leaves. The point $t=1$ is one of those leaves. The center remains marked for $k=1,2$, when the tree is a path.

Starting with the arm ending at the marked leaf, read the arms in counterclockwise order. Their lengths are

```math
\ell_i=2a_i+1,\qquad a_i\ge0,\qquad \sum_{i=1}^k a_i=n.
```

This gives a bijection with ordered weak compositions. Indeed the lengths specify a unique marked plane tree. In the inverse correspondence put the marked center and leaf at 0 and 1 to remove affine ambiguity. The black fiber gives $\Phi=t^kQ^2/L$ with $Q$ monic. The bivalent white vertices give $D^2\mid F-L$ and the marked simple point gives $H(1)=0$. These are precisely the division conditions.

For the extremal solution all zeros of $Q$ lie in $(0,1)$. The interval $[0,1]$ is contained in the tree by the bound $0\le F\le L$ there. It runs along the marked arm and contains all the free black vertices. Thus the extremal composition is $(n,0,\ldots,0)$.

## Invariants and factor degrees

Let $r$ be the number of cyclic shifts preserving the list of lengths, including the identity.

* For odd $k$ take the pair $(r,g)$ where $g=\gcd_i\ell_i$.
* For even $k$ take the tuple $(r,G,d,s)$ with

```math
u_i=\ell_i-(-1)^{i-1}\ell_1,\qquad
G=\gcd_i u_i,\qquad d=\gcd(\ell_1,G),\qquad
s=\#\{i:2G\mid u_i\}.
```

Here $G$ is positive and even. The letters in this tuple are local to this note.

**Theorem.** Each tuple is constant on Galois orbits. Consequently each distinct tuple contributes a rational factor of degree equal to its multiplicity among the compositions. The degree of $C_{k,n,1}^2$ is bounded by the multiplicity of the extremal tuple. For even $k$, the field $K_Q$ contains $\cos(\pi\ell_1/G)$, and the orbit size of $Q$ is divisible by $\varphi(2G/d)/2$.

**Proof.** First forget the marked leaf while retaining the center. Plane automorphisms preserving the colors and center rotate the list of arms, and each preserving shift gives one such automorphism. By the correspondence these are the affine automorphisms of $\Phi$ fixing zero. They are precisely the scalings $t\mapsto\lambda t$ with $\Phi(\lambda t)=\Phi(t)$. Their number is the gcd of the exponents occurring in $\Phi$, hence Galois-invariant.

For the path invariant use [Pakovich, *On trees covering chains or stars*, Theorem 1.1 and Corollary 1.1](https://arxiv.org/pdf/math/0401201). A tree with $N$ edges covers a path with $m$ edges exactly when $m\mid N$ and $m$ divides the sum of the sizes in edges of every pair of adjacent branches at each vertex. The maximal such $m$ is Galois-invariant. At a bivalent vertex the sum is $N$. At the center the sums are $\ell_i+\ell_{i+1}$ with cyclic indices. For odd $k$, pair all arms but one to see that the criterion requires divisibility of each length, which is also sufficient. This includes $k=1$ by the path itself. For even $k$ the adjacent sums have gcd $G$ by successive subtraction, and $G\mid N$ by pairing. This gives exactly $g$ or $G$.

For even $k$ take the maximal path. Its polynomial is Chebyshev up to affine coordinates. The two endpoints must be over 1 because there is a simple point there and the path has even length. Normalizing the endpoint reached by the marked leaf gives

```math
\Phi=(1+T_G(f))/2,\qquad f(1)=1 .
```

Here $T_G(\cos\theta)=\cos(G\theta)$. The polynomial $f$ is unique with this normalization, since $T_G'(1)=G^2$ and formal inversion at 1 determines the Taylor coefficients successively. In particular $f\in K_Q[t]$ and this construction commutes with Galois conjugation.

Label the vertices of the path by $\cos(j\pi/G)$ for $0\le j\le G$. As an arm traverses an edge its image traverses a path edge. At an interior vertex of an arm the local degree of $\Phi$ is two. If its image is interior to the path, $f$ is unramified and the image passes through. At an endpoint $f$ has local degree two and the image turns back. In the cosine parametrization both moves continue the index by one step in the same direction, allowing the index to range over all integers. A leaf must reach a path endpoint.

Following the marked arm from the leaf to the center gives $f(0)=\cos(\ell_1\pi/G)$. This is an interior vertex since $G$ is even and $\ell_1$ odd. The degree of $f$ there is $k/2$. Locally it is a power map of this degree in suitable coordinates, so consecutive arms alternate between the two outgoing directions. For odd $i$ the endpoint index is $\ell_1-\ell_i$, and for even $i$ it is $\ell_1+\ell_i$, in the unrestricted cosine parametrization. Thus $s$ counts exactly the white leaves with $f=1$. Algebraically these are the roots of $H$ at which $f=1$, so their number is invariant.

Finally $\exp(\pi i\ell_1/G)$ has order $2G/d$ because $\ell_1$ is odd. Its unordered pair with its inverse is determined by $f(0)$ as the roots of $Z^2-2f(0)Z+1$. Conjugation preserves the order, proving invariance of $d$. The resulting real cyclotomic subfield has degree $\varphi(2G/d)/2$ since $2G/d\ge4$. This proves the divisibility statement. The remaining factor and bound assertions follow by taking products over invariant sets and using $Y(Q_*)\in K_{Q_*}$.

## Complete answer for order two

Let $b=n+1$. There is one orbit for each odd divisor $d$ of $b$. Its degree and splitting group, for both the separating eliminant and the squared values, are

```math
\frac{\varphi(4b/d)}{2},\qquad
(\mathbb Z/(4b/d)\mathbb Z)^\times/\{\pm1\}.
```

The squared sharp constant belongs to the orbit for $d=1$. Its field is the splitting field of the whole eliminant.

Indeed $G=\ell_1+\ell_2=2b$, so $f$ is linear. Put $c=\cos(\pi\ell_1/(2b))$. Then

```math
f(t)=c+(1-c)t,\qquad \Phi=T_b(f)^2 .
```

The allowed $\ell_1$ run over the odd integers between 0 and $2b$. The polynomial $Q$ is determined over $\mathbb Q(c)$ by making $T_b(f)/t$ monic. Conversely $c\in K_Q$. From $(1-c^2)T_b'(c)^2=b^2$ at this zero of $T_b$ we obtain

```math
[t^2]\Phi=\frac{b^2(1-c)}{1+c},\qquad
Y(Q)=\frac{16(1+c)}{b^2(1-c)} .
```

The latter expression has a rational inverse in $c$. The primitive roots of unity of order $4b/d$ give exactly the values with $\gcd(\ell_1,2b)=d$ up to inversion. The formulas for the orbit and group follow. The extremal $\ell_1=2b-1$ gives $d=1$, and the other real cyclotomic fields are contained in this one. This includes the trivial case $n=0$.

## Tests and open point

[The exact test](../numerics/check_marked_trees.py) compares the tuple counts with a separate calculation using the original division equations. It constructs a Gröbner basis over $\mathbb Q$, forms the multiplication matrix of a linear form in the quotient algebra, checks that its characteristic polynomial is square-free and factors it over $\mathbb Q$. All 17 cases in the script agree. For $(k,n)=(4,4)$ the degrees are $1,2,2,6,24$. For $(12,2)$ they are $2,4,8,16,48$.

The proof is by hand. Subtractable and Lean checked the elementary polynomial identity for the order-two scaling after inserting the derivative relation, and the cross multiplications for injectivity and monotonicity. The literature checked included Shabat polynomials, plane-tree orbits, and coverings by paths. The unmarked path criterion above is Pakovich's. Whether the tuples always describe single orbits at higher orders remains a conjecture.

The original draft and the proposed invariants were contributed by Claude Opus.
