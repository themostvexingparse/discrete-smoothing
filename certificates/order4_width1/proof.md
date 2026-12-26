# question

## Given

- `def poly41 (y : Real) := 4 · y³ + 27 · y − 27`

## div_k4_n1_int: proven

`forall t y : Real, 729 · t⁴ · (t − y)² − 16 · y⁶ = (3 · t − 2 · y)² · (81 · t⁴ − 54 · t³ · y − 27 · t² · y² − 12 · t · y³ − 4 · y⁴)`

That is: `t : Real, y : Real, 729 · t⁴ · (t − y)² − 16 · y⁶ = (3 · t − 2 · y)² · (81 · t⁴ − 54 · t³ · y − 27 · t² · y² − 12 · t · y³ − 4 · y⁴)`

#### `equal (((729 · (t_)⁴) · ((t_ − y))²) − (16 · (y)⁶)) = ((((3 · t_) − (2 · y)))² · (((((81 · (t_)⁴) − ((54 · (t_)³) · y)) − ((27 · (t_)²) · (y)²)) − ((12 · t_) · (y)³)) − (4 · (y)⁴)))`: proven

1. Both sides are the same:
   - `729·t_⁴·y² − 1458·t_⁵·y + 729·t_⁶ − 16·y⁶ = 729·t_⁴·y² − 1458·t_⁵·y + 729·t_⁶ − 16·y⁶`

∎

## boundary_k4_n1: proven

`forall y : Real, 81 − 54 · y − 27 · y² − 12 · y³ − 4 · y⁴ = −(y + 3) · poly41 y`

That is: `y : Real, 81 − 54 · y − 27 · y² − 12 · y³ − 4 · y⁴ = −(y + 3) · (4 · y³ + 27 · y − 27)`

#### `equal ((((81 − (54 · y)) − (27 · (y)²)) − (12 · (y)³)) − (4 · (y)⁴)) = ((−(y + 3)) · (((4 · (y)³) + (27 · y)) − 27))`: proven

1. Both sides are the same:
   - `−4·y⁴ − 12·y³ − 27·y² − 54·y + 81 = −4·y⁴ − 12·y³ − 27·y² − 54·y + 81`

∎

## bracket_lo_k4_n1: proven

`poly41 (894/1000) < 0`

That is: `4 · (894 / 1000)³ + 27 · (894 / 1000) − 27 < 0`

#### 1. `(((4 · ((894 / 1000))³) + (27 · (894 / 1000))) − 27) < 0`: proven

1. suppose `0.0039320… ≤ 0`
2. `0.0039320… ≥ 0.003932`, contradicts 1

∎

## bracket_hi_k4_n1: proven

`poly41 (895/1000) > 0`

That is: `0 < 4 · (895 / 1000)³ + 27 · (895 / 1000) − 27`

#### 1. `0 < (((4 · ((895 / 1000))³) + (27 · (895 / 1000))) − 27)`: proven

1. suppose `0.032669… ≤ 0`
2. `0.032669… ≥ 0.032669`, contradicts 1

∎

## mono_k4_n1: proven

`forall y : Real, 12 · y² + 27 > 0`

That is: `y : Real, 0 < 12 · y² + 27`

#### 1. `0 < ((12 · (y)²) + 27)`: proven

1. suppose `12·y² + 27 ≤ 0`
2. fact 1: `y² ≥ 0` (a square)
3. 1/27·(1) + 4/9·fact 1: `1 ≤ 0`, contradiction

∎

## cardano_k4_n1: proven

`forall u v : Real, u³ − v³ = 2 −> u · v = 1 −> poly41 (3 · (u − v) / 2) = 0`

That is: `u : Real, v : Real, u³ − v³ = 2 −> u · v = 1 −> 4 · (3 · (u − v) / 2)³ + 27 · (3 · (u − v) / 2) − 27 = 0`

- h1: `((u)³ − (v)³) = 2`
- h2: `(u · v) = 1`

#### 1. `(((4 · (((3 · (u − v)) / 2))³) + (27 · ((3 · (u − v)) / 2))) − 27) ≤ 0`: proven

1. suppose `4·(1.5·(u − v))³ + 40.5·(u − v) > 27`
2. (1) + 13.5·h1 − 40.5·u·h2 + 40.5·v·h2: `0 < 0`, contradiction

∎ uses h1, h2; the laws weren't shown to be consistent

#### 2. `(((4 · (((3 · (u − v)) / 2))³) + (27 · ((3 · (u − v)) / 2))) − 27) ≥ 0`: proven

3. suppose `4·(1.5·(u − v))³ + 40.5·(u − v) < 27`
4. (3) − 13.5·h1 + 40.5·u·h2 − 40.5·v·h2: `0 < 0`, contradiction

∎ uses h1, h2; the laws weren't shown to be consistent

## equal_peaks_k4_n1: proven

`forall y : Real, poly41 y = 0 −> 729 · (2 · y / 3)⁴ · (2 · y / 3 − y)² = 16 · y⁶ and 729 · (1 − y)² = 16 · y⁶`

It is enough to show 2 claims:

1. `y : Real, 4 · y³ + 27 · y − 27 = 0 −> 729 · (2 · y / 3)⁴ · (2 · y / 3 − y)² = 16 · y⁶`
2. `y : Real, 4 · y³ + 27 · y − 27 = 0 −> 729 · (1 − y)² = 16 · y⁶`

### Claim 1: `y : Real, 4 · y³ + 27 · y − 27 = 0 −> 729 · (2 · y / 3)⁴ · (2 · y / 3 − y)² = 16 · y⁶`

#### `equal ((729 · (((2 · y) / 3))⁴) · ((((2 · y) / 3) − y))²) = (16 · (y)⁶)`: proven

1. Both sides are the same:
   - `16·y⁶ = 16·y⁶`

∎

### Claim 2: `y : Real, 4 · y³ + 27 · y − 27 = 0 −> 729 · (1 − y)² = 16 · y⁶`

- h1: `(((4 · (y)³) + (27 · y)) − 27) = 0`

#### 1. `(729 · ((1 − y))²) ≤ (16 · (y)⁶)`: proven

1. suppose `16·y⁶ < 729·(1 − y)²`
2. (1) − 27·h1 + 27·y·h1 − 4·y³·h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

#### 2. `(729 · ((1 − y))²) ≥ (16 · (y)⁶)`: proven

3. suppose `729·(1 − y)² < 16·y⁶`
4. (3) + 27·h1 − 27·y·h1 + 4·y³·h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

---

- div_k4_n1_int: accepted by the kernel (world.py), 1 answers
-   outside the kernel: that these statements mean what the question says (identities.py)
-   outside the kernel: that i^2 = -1, and exp(i*x) = cos(x) + i*sin(x)
- boundary_k4_n1: accepted by the kernel (world.py), 1 answers
-   outside the kernel: that these statements mean what the question says (identities.py)
-   outside the kernel: that i^2 = -1, and exp(i*x) = cos(x) + i*sin(x)
- bracket_lo_k4_n1: accepted by the kernel (world.py), 1 answers
- bracket_hi_k4_n1: accepted by the kernel (world.py), 1 answers
- mono_k4_n1: accepted by the kernel (world.py), 1 answers
- cardano_k4_n1: accepted by the kernel (world.py), 1 answers
- equal_peaks_k4_n1: accepted by the kernel (world.py), 2 answers
-   outside the kernel: that these statements mean what the question says (identities.py)
-   outside the kernel: that i^2 = -1, and exp(i*x) = cos(x) + i*sin(x)
- checked by Lean 4.36.0, independently, without sorry: 10 theorems accepted
- `answer.proof.json` is the answer as it was saved.
