# question

## Given

- `def poly31 (y : Real) := 12 · y³ + 40 · y² + 100 · y − 125`

## k1_n1_class1: proven

`forall t : Real, 1 − 9 · t · (1 − 4 · t / 3)² = (1 − t) · (1 − 4 · t)²`

That is: `t : Real, 1 − 9 · t · (1 − 4 · t / 3)² = (1 − t) · (1 − 4 · t)²`

#### `equal (1 − ((9 · t_) · ((1 − ((4 · t_) / 3)))²)) = ((1 − t_) · ((1 − (4 · t_)))²)`: proven

1. Both sides are the same:
   - `−16·t_³ + 24·t_² − 9·t_ + 1 = −16·t_³ + 24·t_² − 9·t_ + 1`

∎

## k1_n1_class2: proven

`forall t : Real, 4 − 27 · t · (1 − t)² = (4 − 3 · t) · (1 − 3 · t)²`

That is: `t : Real, 4 − 27 · t · (1 − t)² = (4 − 3 · t) · (1 − 3 · t)²`

#### `equal (4 − ((27 · t_) · ((1 − t_))²)) = ((4 − (3 · t_)) · ((1 − (3 · t_)))²)`: proven

1. Both sides are the same:
   - `−27·t_³ + 54·t_² − 27·t_ + 4 = −27·t_³ + 54·t_² − 27·t_ + 4`

∎

## k1_n1_class2_pos: proven

`forall t in [0, 1], 4 − 3 · t > 0`

That is: `t : Real, 0 ≤ t −> t ≤ 1 −> 0 < 4 − 3 · t`

#### 1. `0 < (4 − (3 · t_))`: proven

1. suppose `3·t_ ≥ 4`
2. fact 1: `t_² ≥ 0` (a square)
3. 0.25·(1) + 0.5625·t_²·(1) + 0.1875·t_·(1) + (−1.6875·t_ + 1.6875)·fact 1: `1 ≤ 0`, contradiction

∎

## k2_n1_class2: proven

`forall t : Real, 1 − 4 · t · (1 − t) = (1 − 2 · t)²`

That is: `t : Real, 1 − 4 · t · (1 − t) = (1 − 2 · t)²`

#### `equal (1 − ((4 · t_) · (1 − t_))) = ((1 − (2 · t_)))²`: proven

1. Both sides are the same:
   - `4·t_² − 4·t_ + 1 = 4·t_² − 4·t_ + 1`

∎

## k2_n1_class1_div: proven

`forall t y : Real, 16 · t² · (t − y)² − y⁴ = (2 · t − y)² · (4 · t² − 4 · t · y − y²)`

That is: `t : Real, y : Real, 16 · t² · (t − y)² − y⁴ = (2 · t − y)² · (4 · t² − 4 · t · y − y²)`

#### `equal (((16 · (t_)²) · ((t_ − y))²) − (y)⁴) = ((((2 · t_) − y))² · (((4 · (t_)²) − ((4 · t_) · y)) − (y)²))`: proven

1. Both sides are the same:
   - `16·t_²·y² − 32·t_³·y + 16·t_⁴ − y⁴ = 16·t_²·y² − 32·t_³·y + 16·t_⁴ − y⁴`

∎

## k2_n1_class1_root: proven

`forall y : Real, 4 − 4 · y − y² = 0 −> 16 · (y / 2)² · (y / 2 − y)² = y⁴ and 16 · (1 − y)² = y⁴`

It is enough to show 2 claims:

1. `y : Real, 4 − 4 · y − y² = 0 −> 16 · (y / 2)² · (y / 2 − y)² = y⁴`
2. `y : Real, 4 − 4 · y − y² = 0 −> 16 · (1 − y)² = y⁴`

### Claim 1: `y : Real, 4 − 4 · y − y² = 0 −> 16 · (y / 2)² · (y / 2 − y)² = y⁴`

#### `equal ((16 · ((y / 2))²) · (((y / 2) − y))²) = (y)⁴`: proven

1. Both sides are the same:
   - `y⁴ = y⁴`

∎

### Claim 2: `y : Real, 4 − 4 · y − y² = 0 −> 16 · (1 − y)² = y⁴`

- h1: `((4 − (4 · y)) − (y)²) = 0`

#### 1. `(16 · ((1 − y))²) ≤ (y)⁴`: proven

1. suppose `y⁴ < 16·(1 − y)²`
2. (1) + 4·h1 − 4·y·h1 + y²·h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

#### 2. `(16 · ((1 − y))²) ≥ (y)⁴`: proven

3. suppose `16·(1 − y)² < y⁴`
4. (3) − 4·h1 + 4·y·h1 − y²·h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

## k2_n1_class1_bracket: proven

`(4 − 4 · (828/1000) − (828/1000)² > 0) and (4 − 4 · (829/1000) − (829/1000)² < 0)`

That is: `4 − 4 · (829 / 1000) − (829 / 1000)² < 0`

#### 1. `((4 − (4 · (829 / 1000))) − ((829 / 1000))²) < 0`: proven

1. suppose `0.003241 ≤ 0`
2. `0.003241 ≥ 0.003241`, contradicts 1

∎

## k3_n1_class1_div: proven

`forall t y : Real, 3125 · t³ · (t − y)² − 108 · y⁵ = (5 · t − 3 · y)² · (125 · t³ − 100 · t² · y − 40 · t · y² − 12 · y³)`

That is: `t : Real, y : Real, 3125 · t³ · (t − y)² − 108 · y⁵ = (5 · t − 3 · y)² · (125 · t³ − 100 · t² · y − 40 · t · y² − 12 · y³)`

#### `equal (((3125 · (t_)³) · ((t_ − y))²) − (108 · (y)⁵)) = ((((5 · t_) − (3 · y)))² · ((((125 · (t_)³) − ((100 · (t_)²) · y)) − ((40 · t_) · (y)²)) − (12 · (y)³)))`: proven

1. Both sides are the same:
   - `3125·t_³·y² − 6250·t_⁴·y + 3125·t_⁵ − 108·y⁵ = 3125·t_³·y² − 6250·t_⁴·y + 3125·t_⁵ − 108·y⁵`

∎

## k3_n1_class1_bracket: proven

`poly31 (869/1000) < 0 and poly31 (870/1000) > 0`

That is: `0 < 12 · (870 / 1000)³ + 40 · (870 / 1000)² + 100 · (870 / 1000) − 125`

#### 1. `0 < ((((12 · ((870 / 1000))³) + (40 · ((870 / 1000))²)) + (100 · (870 / 1000))) − 125)`: proven

1. suppose `0.17803… ≤ 0`
2. `0.17803… ≥ 0.17803`, contradicts 1

∎

---

- k1_n1_class1: accepted by the kernel (world.py), 1 answers
-   outside the kernel: that these statements mean what the question says (identities.py)
-   outside the kernel: that i^2 = -1, and exp(i*x) = cos(x) + i*sin(x)
- k1_n1_class2: accepted by the kernel (world.py), 1 answers
-   outside the kernel: that these statements mean what the question says (identities.py)
-   outside the kernel: that i^2 = -1, and exp(i*x) = cos(x) + i*sin(x)
- k1_n1_class2_pos: accepted by the kernel (world.py), 1 answers
- k2_n1_class2: accepted by the kernel (world.py), 1 answers
-   outside the kernel: that these statements mean what the question says (identities.py)
-   outside the kernel: that i^2 = -1, and exp(i*x) = cos(x) + i*sin(x)
- k2_n1_class1_div: accepted by the kernel (world.py), 1 answers
-   outside the kernel: that these statements mean what the question says (identities.py)
-   outside the kernel: that i^2 = -1, and exp(i*x) = cos(x) + i*sin(x)
- k2_n1_class1_root: accepted by the kernel (world.py), 2 answers
-   outside the kernel: that these statements mean what the question says (identities.py)
-   outside the kernel: that i^2 = -1, and exp(i*x) = cos(x) + i*sin(x)
- k2_n1_class1_bracket: accepted by the kernel (world.py), 1 answers
- k3_n1_class1_div: accepted by the kernel (world.py), 1 answers
-   outside the kernel: that these statements mean what the question says (identities.py)
-   outside the kernel: that i^2 = -1, and exp(i*x) = cos(x) + i*sin(x)
- k3_n1_class1_bracket: accepted by the kernel (world.py), 1 answers
- checked by Lean 4.36.0, independently, without sorry: 11 theorems accepted
- `answer.proof.json` is the answer as it was saved.
