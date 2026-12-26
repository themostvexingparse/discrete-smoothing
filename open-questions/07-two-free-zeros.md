# A single orbit at width two in class 1

**Theorem.** Let $p\ge7$ be prime and $k=p-4$. At width $n=2$ in class 1, the $k(k+1)/2$ complex solutions of the division system form a single orbit under $\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$. The polynomial of squared values is irreducible of the same degree. In particular

```math
[\mathbb Q(C_{k,2,1}^2):\mathbb Q]=\frac{k(k+1)}2 .
```

This proves the single-orbit prediction of [the marked tree note](03-marked-trees.md) for an infinite family beyond width one. Indeed, since $k$ is odd and two increments are distributed over $k$ arms, some arm has length one and no nonidentity rotation preserves the list. Thus the only tuple is $(1,1)$.

**Separation for every odd order.** More generally, whenever $k\ge3$ is odd, the squared values separate all solutions, so the degree of the squared sharp constant equals the orbit size of the extremal solution. Primality of $k+4$ is used only for transitivity on the unmarked classes.

There is a nontrivial block system in the permutation action. Forgetting which leaf was marked gives $(k+1)/2$ blocks of size $k$. Accordingly the Galois group embeds in $S_k\wr S_{(k+1)/2}$ in its action on these blocks. We do not determine the full group.

## Normalize one free zero

First let $k\ge3$ be any odd integer and set $p=k+4$ without assuming primality yet. Put the center at 0 and the two free black vertices at 1 and $c$. The mark is now a white leaf $\lambda$. In these coordinates let

```math
F(t)=t^k(t-1)^2(t-c)^2,\quad
D(t)=pt^2-(k+2)(1+c)t+kc=p(t-x)(t-y).
```

Then $F'=t^{k-1}(t-1)(t-c)D$. The two distinct critical points $x,y$ give the common level $L=F(x)=F(y)\ne0$. Write

```math
G(c)=\frac{F(x)-F(y)}{(x-y)^3}.
```

Here the polynomial expression on the right is understood by substituting the critical points into the symmetric divided difference

```math
\mathcal H_{x,y}(f)=
\frac{f(x)-f(y)-(x-y)(f'(x)+f'(y))/2}{(x-y)^3}.
```

The numerator is divisible by $(x-y)^3$ by Taylor expansion, with diagonal value of the quotient $-f'''(x)/12$. On a monomial of degree $j$ the quotient vanishes for $j<3$ and otherwise is homogeneous of degree $j-3$ over $\mathbb Z[1/2]$. Therefore $G$ is a polynomial of degree at most $p-3=k+1$ since $x+y$ and $xy$ are affine in $c$ and the coefficient of $t^j$ in $F$ has degree at most $p-j$ in $c$. It is not zero, as $c=0$ gives critical points $0,(k+2)/p$ with unequal values.

By Proposition 5.1 of the paper there are $k(k+1)/2$ solutions with the mark at 1. Ordering the two free zeros doubles this number. Each ordered solution gives a pair $(c,\lambda)$ as above by dividing coordinates by the first free zero. The inverse map has free zeros $1/\lambda,c/\lambda$. For a given $c$ arising this way there are at most $k$ choices of $\lambda$, since $F-L$ has degree $k+4$ and vanishes doubly at both $x$ and $y$. Thus $G$ has exactly $k+1$ roots, all simple, and each gives all $k$ possible simple roots $\lambda$ of $F-L$.

Interchanging the two free zeros sends $(c,\lambda)$ to $(1/c,\lambda/c)$. We have $c\ne1$ by simplicity and $c\ne-1$ since then $F$ is odd and the two opposite critical points cannot have the same nonzero level. Thus the unmarked classes are parametrized by $u=(1+c)^2/c$, which identifies exactly these reciprocal pairs. Each class has $k$ markings. Returning to the paper's coordinate gives the squared value

```math
Y=4^k\frac{L}{\lambda^k c^2}
=4^k\left(\frac{(\lambda-1)(\lambda-c)}c\right)^2 .
```

## The marks at 2

The polynomial $G/4$ is integral at 2 and reduces to

```math
\frac{1-c^{k+2}}{1-c}.
```

To check it, evaluate at any unit $c$ whose residue is different from 1 in a finite unramified extension of $\mathbb Q_2$. The two roots of $D$ reduce to $1,c$ respectively. Using $D(1)=2(1-c)$ and $D(c)=2c(c-1)$ shows that $(x-1)/2$ reduces to 1 and $(y-c)/2$ to $c$. Hence $F(x)/4,F(y)/4$ reduce to $(1-c)^2,c^{k+2}(1-c)^2$. Division by $(x-y)^3$ proves the formula at these arguments. Taking $k+2$ distinct such residues and inverting the unit-determinant Vandermonde matrix proves the coefficient assertion.

The reduction has full degree and is square-free since $k+2$ is odd. All $c$ thus belong to the maximal unramified extension at 2. The same evaluation gives $v_2(L)=2$, with $v_2(2)=1$. Of the roots of $F-L$ the double ones account for both double residues $1,c$, so each simple root reduces to 0. It follows that $v_2(\lambda)=2/k$. This denominator is $k$. The polynomial $(F-L)/D^2$ has degree $k$ over $\mathbb Q(c)$ because the common level is defined there. Thus the Galois group over $\mathbb Q(c)$ acts transitively on the marks.

## The squared values distinguish the solutions

Work in an algebraic closure of $\mathbb Q_2$ and let $K$ be the maximal unramified extension. For each pair $(c,\lambda)$, both $c$ and $L$ belong to $K$, and $[K(\lambda):K]=k$ by the valuation just computed. If $(c',\lambda')$ gives the same $Y$, put $\mu=\lambda'/\lambda$. By the first expression for $Y$,

```math
\mu^k=\frac{L'c^2}{L(c')^2}.
```

The right side is a unit of $K$. Since $k$ is odd and the residue field is algebraically closed, all its $k$-th roots belong to $K$ by Hensel's lemma. In particular $\mu\in K$. By the second expression for $Y$,

```math
(1-\mu\lambda)(1-\mu\lambda/c')=\pm(1-\lambda)(1-\lambda/c).
```

These are polynomials of degree two in $\lambda$ over $K$. As $k\ge3$ they must agree identically. The constant terms force the plus sign, and the roots give $\lbrace 1/\mu,c'/\mu\rbrace=\lbrace 1,c\rbrace$. Thus the pairs coincide up to swapping the two free zeros. This proves separation.

## The unmarked classes at p

Now assume $p$ prime, let $b=(p-3)/2$, and write $v(p)=1$ in an algebraic closure of $\mathbb Q_p$. Choose $\pi^2=p$. Set

```math
c=-1+\pi z,\quad X=\pi x,\quad Z=\pi y,\quad
M=(X+Z)/2=(p-2)z/2,\quad \delta=(X-Z)/2,\quad
\Delta=\delta^2=M^2-kc .
```

Define

```math
U(T)=\pi^p F(T/\pi)=T^k(T-\pi)^2(T-\pi c)^2,
\qquad J(z)=\pi^{p-3}G(-1+\pi z)=\mathcal H_{X,Z}(U).
```

The symmetric functions of $X,Z$ are integral polynomials in $z$. In $U$ the coefficient of $T^{p-1}$ is $-2\pi(1+c)=-2pz$, and every lower coefficient is divisible by $p$. By the binomial theorem $\mathcal H_{X,Z}(T^p)$ is congruent to $(X-Z)^{p-3}$ modulo $p$. Consequently

```math
J(z)=2^{p-3}\Delta^b+pE(z)
```

where $E$ has coefficients in the valuation ring of $\mathbb Q_p(\pi)$. The reduction of $J$ is a nonzero multiple of $(z^2-4)^b$. It has full degree, so all roots are integral and reduce to the two centers $z=\pm2$.

At either lift $z_0$ with $\Delta=0$ we have $X=Z=M$ a unit. Differentiating gives $U'=p T^{k-1}(T-\pi)(T-\pi c)(T-X)(T-Z)$, so

```math
E(z_0)=-M^{k-1}(M-\pi)(M-\pi c)/6.
```

In particular $E$ is a unit at every root of $J$, with reduction $-2^{p-3}/6$ since $M$ reduces to $\pm2$. Thus

```math
v(\Delta)=1/b,\qquad \overline{\delta^{p-3}/p}=1/6 ,
```

where a bar denotes reduction. But $\Delta/c=(p-2)^2 u/(4p)-k$ belongs to $\mathbb Q(u)$ and has valuation $1/b$. Therefore $u$ has degree at least $b$ and there are exactly $b$ possible values. This proves transitivity of the unmarked classes. Together with transitivity of the markings it gives one orbit on all solutions.

## Checks and literature

The proof is by hand. The calculation in [the exact script](../numerics/check_two_roots.py) works with both free coefficients in the original division system, forms multiplication by $Q(1)/Q(0)$ in its quotient algebra and factors the characteristic polynomial of its square. The degrees at $k=3,5,7,9$ are $6,15,28,45$, each irreducible and simple. The case $k=5$ also tests separation at a composite total degree.

The search covered prime-degree trees, arithmetic of plane trees, marked leaves and Galois orbits. Related local ramification arguments appear in [Kochetkov, *On arithmetic of plane trees*](https://arxiv.org/abs/1711.03393), which discusses Zapponi's work on prime-degree trees. The proof above supplies the needed local computations directly, including the extra marking and the squared value.
