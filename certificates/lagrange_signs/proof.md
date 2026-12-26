# question

## interp_n1: proven

`forall a0 a1 x0 x1 : Real, (x1 − x0) · a0 = (a0 + a1 · x0) · x1 − (a0 + a1 · x1) · x0`

That is: `a0 : Real, a1 : Real, x0 : Real, x1 : Real, (x1 − x0) · a0 = (a0 + a1 · x0) · x1 − (a0 + a1 · x1) · x0`

#### `equal ((x1 − x0) · a0) = (((a0 + (a1 · x0)) · x1) − ((a0 + (a1 · x1)) · x0))`: proven

1. Both sides are the same:
   - `−a0·x0 + a0·x1 = −a0·x0 + a0·x1`

∎

## weights_sign_n1: proven

`forall x0 x1 : Real, x0 > 0 −> x1 > x0 −> x1 · (x1 − x0) > 0 and (−x0) · (x1 − x0) < 0`

It is enough to show 2 claims:

1. `x0 : Real, x1 : Real, 0 < x0 −> x0 < x1 −> 0 < x1 · (x1 − x0)`
2. `x0 : Real, x1 : Real, 0 < x0 −> x0 < x1 −> −x0 · (x1 − x0) < 0`

### Claim 1: `x0 : Real, x1 : Real, 0 < x0 −> x0 < x1 −> 0 < x1 · (x1 − x0)`

- h1: `0 < x0`
- h2: `x0 < x1`

#### 1. `0 < (x1 · (x1 − x0))`: proven

1. suppose `x1·(x1 − x0) ≤ 0`
2. fact 1: `x0·(x0 − x1) < 0` (product of two inequalities)
3. fact 2: `(x0 − x1)² > 0` (product of two inequalities)
4. 0.5·(1) + 0.5·fact 1 + 0.5·fact 2: `0 < 0`, contradiction

∎ uses h1, h2; the laws weren't shown to be consistent

### Claim 2: `x0 : Real, x1 : Real, 0 < x0 −> x0 < x1 −> −x0 · (x1 − x0) < 0`

- h1: `0 < x0`
- h2: `x0 < x1`

#### 1. `((−x0) · (x1 − x0)) < 0`: proven

1. suppose `x0·(x1 − x0) ≤ 0`
2. fact 1: `x0·(x0 − x1) < 0` (product of two inequalities)
3. (1) + fact 1: `0 < 0`, contradiction

∎ uses h1, h2; the laws weren't shown to be consistent

## unique_n1: proven

`forall u0 u1 w0 w1 : Real, w0 > 0 −> w1 < 0 −> u0 ≤ 0 −> u1 ≥ 0 −> u0 · w0 + u1 · w1 = 0 −> u0 = 0 and u1 = 0`

It is enough to show 2 claims:

1. `u0 : Real, u1 : Real, w0 : Real, w1 : Real, 0 < w0 −> w1 < 0 −> u0 ≤ 0 −> 0 ≤ u1 −> u0 · w0 + u1 · w1 = 0 −> u0 = 0`
2. `u0 : Real, u1 : Real, w0 : Real, w1 : Real, 0 < w0 −> w1 < 0 −> u0 ≤ 0 −> 0 ≤ u1 −> u0 · w0 + u1 · w1 = 0 −> u1 = 0`

### Claim 1: `u0 : Real, u1 : Real, w0 : Real, w1 : Real, 0 < w0 −> w1 < 0 −> u0 ≤ 0 −> 0 ≤ u1 −> u0 · w0 + u1 · w1 = 0 −> u0 = 0`

- h1: `0 < w0`
- h2: `w1 < 0`
- h3: `((u0 · w0) + (u1 · w1)) = 0`

#### 1. `u0 ≤ 0`: proven

1. suppose `u0 > 0`
2. fact 1: `w1·u0 < 0` (product of two inequalities)
3. fact 1 − u0·h2: `0 < 0`, contradiction

∎ uses h2; the laws weren't shown to be consistent

#### 2. `u0 ≥ 0`: proven

4. suppose `u0 < 0`
5. fact 1: `w0·u0 < 0` (product of two inequalities)
6. fact 1 + u1·h2 − h3: `0 < 0`, contradiction

∎ uses h1, h2, h3; the laws weren't shown to be consistent

### Claim 2: `u0 : Real, u1 : Real, w0 : Real, w1 : Real, 0 < w0 −> w1 < 0 −> u0 ≤ 0 −> 0 ≤ u1 −> u0 · w0 + u1 · w1 = 0 −> u1 = 0`

- h1: `0 < w0`
- h2: `w1 < 0`
- h3: `((u0 · w0) + (u1 · w1)) = 0`

#### 1. `u1 ≤ 0`: proven

1. suppose `u1 > 0`
2. fact 1: `w1·u1 < 0` (product of two inequalities)
3. fact 1 − u0·h1 − h3: `0 < 0`, contradiction

∎ uses h1, h2, h3; the laws weren't shown to be consistent

#### 2. `u1 ≥ 0`: proven

4. suppose `u1 < 0`
5. fact 1: `w0·u1 < 0` (product of two inequalities)
6. fact 1 + u1·h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

## interp_n2: proven

`forall a0 a1 a2 x0 x1 x2 : Real, (x1 − x0) · (x2 − x0) · (x2 − x1) · a0 = (a0 + a1 · x0 + a2 · x0²) · x1 · x2 · (x2 − x1) − (a0 + a1 · x1 + a2 · x1²) · x0 · x2 · (x2 − x0) + (a0 + a1 · x2 + a2 · x2²) · x0 · x1 · (x1 − x0)`

That is: `a0 : Real, a1 : Real, a2 : Real, x0 : Real, x1 : Real, x2 : Real, (x1 − x0) · (x2 − x0) · (x2 − x1) · a0 = (a0 + a1 · x0 + a2 · x0²) · x1 · x2 · (x2 − x1) − (a0 + a1 · x1 + a2 · x1²) · x0 · x2 · (x2 − x0) + (a0 + a1 · x2 + a2 · x2²) · x0 · x1 · (x1 − x0)`

#### `equal ((((x1 − x0) · (x2 − x0)) · (x2 − x1)) · a0) = (((((((a0 + (a1 · x0)) + (a2 · (x0)²)) · x1) · x2) · (x2 − x1)) − (((((a0 + (a1 · x1)) + (a2 · (x1)²)) · x0) · x2) · (x2 − x0))) + (((((a0 + (a1 · x2)) + (a2 · (x2)²)) · x0) · x1) · (x1 − x0)))`: proven

1. Both sides are the same:
   - `a0·x0·x1² − a0·x0·x2² − a0·x0²·x1 + a0·x0²·x2 + a0·x1·x2² − a0·x1²·x2 = a0·x0·x1² − a0·x0·x2² − a0·x0²·x1 + a0·x0²·x2 + a0·x1·x2² − a0·x1²·x2`

∎

## weights_sign_n2: proven

`forall x0 x1 x2 : Real, x0 > 0 −> x1 > x0 −> x2 > x1 −> x1 · x2 · (x2 − x1) > 0 and (−x0 · x2 · (x2 − x0)) < 0 and x0 · x1 · (x1 − x0) > 0`

It is enough to show 3 claims:

1. `x0 : Real, x1 : Real, x2 : Real, 0 < x0 −> x0 < x1 −> x1 < x2 −> 0 < x1 · x2 · (x2 − x1)`
2. `x0 : Real, x1 : Real, x2 : Real, 0 < x0 −> x0 < x1 −> x1 < x2 −> −x0 · x2 · (x2 − x0) < 0`
3. `x0 : Real, x1 : Real, x2 : Real, 0 < x0 −> x0 < x1 −> x1 < x2 −> 0 < x0 · x1 · (x1 − x0)`

### Claim 1: `x0 : Real, x1 : Real, x2 : Real, 0 < x0 −> x0 < x1 −> x1 < x2 −> 0 < x1 · x2 · (x2 − x1)`

- h1: `0 < x0`
- h2: `x0 < x1`
- h3: `x1 < x2`

#### 1. `0 < ((x1 · x2) · (x2 − x1))`: proven

1. suppose `x1·x2·(x2 − x1) ≤ 0`
2. fact 1: `x0² > 0` (product of two inequalities)
3. fact 2: `x0·(x0 − x1) < 0` (product of two inequalities)
4. fact 3: `x0·(x1 − x2) < 0` (product of two inequalities)
5. fact 4: `(x0 − x1)² > 0` (product of two inequalities)
6. fact 5: `(x0 − x1)·(x1 − x2) > 0` (product of two inequalities)
7. fact 5: `x0²·(x1 − x2) < 0` (product of two inequalities)
8. fact 6: `x0·(x0 − x1)·(x1 − x2) > 0` (product of two inequalities)
9. fact 7: `x0·(x1 − x2)² > 0` (product of two inequalities)
10. fact 8: `(x0 − x1)²·(x1 − x2) < 0` (product of two inequalities)
11. fact 9: `(x0 − x1)·(x1 − x2)² < 0` (product of two inequalities)
12. 1/6·(1) + 1/6·fact 5 + 1/3·fact 6 + 1/6·fact 7 + 1/6·fact 8 + 1/6·fact 9: `0 < 0`, contradiction

∎ uses h1, h2, h3; the laws weren't shown to be consistent

### Claim 2: `x0 : Real, x1 : Real, x2 : Real, 0 < x0 −> x0 < x1 −> x1 < x2 −> −x0 · x2 · (x2 − x0) < 0`

- h1: `0 < x0`
- h2: `x0 < x1`
- h3: `x1 < x2`

#### 1. `(((−x0) · x2) · (x2 − x0)) < 0`: proven

1. suppose `x0·x2·(x2 − x0) ≤ 0`
2. fact 1: `x0² > 0` (product of two inequalities)
3. fact 2: `x0·(x0 − x1) < 0` (product of two inequalities)
4. fact 3: `x0·(x1 − x2) < 0` (product of two inequalities)
5. fact 3: `x0²·(x0 − x1) < 0` (product of two inequalities)
6. fact 4: `x0²·(x1 − x2) < 0` (product of two inequalities)
7. fact 5: `x0·(x0 − x1)² > 0` (product of two inequalities)
8. fact 6: `x0·(x0 − x1)·(x1 − x2) > 0` (product of two inequalities)
9. fact 7: `x0·(x1 − x2)² > 0` (product of two inequalities)
10. 1/6·(1) + 1/6·fact 3 + 1/6·fact 4 + 1/6·fact 5 + 1/3·fact 6 + 1/6·fact 7: `0 < 0`, contradiction

∎ uses h1, h2, h3; the laws weren't shown to be consistent

### Claim 3: `x0 : Real, x1 : Real, x2 : Real, 0 < x0 −> x0 < x1 −> x1 < x2 −> 0 < x0 · x1 · (x1 − x0)`

- h1: `0 < x0`
- h2: `x0 < x1`

#### 1. `0 < ((x0 · x1) · (x1 − x0))`: proven

1. suppose `x0·x1·(x1 − x0) ≤ 0`
2. fact 1: `x0² > 0` (product of two inequalities)
3. fact 2: `x0·(x0 − x1) < 0` (product of two inequalities)
4. fact 2: `x0²·(x0 − x1) < 0` (product of two inequalities)
5. fact 3: `x0·(x0 − x1)² > 0` (product of two inequalities)
6. 0.5·(1) + 0.5·fact 2 + 0.5·fact 3: `0 < 0`, contradiction

∎ uses h1, h2; the laws weren't shown to be consistent

## unique_n2: proven

`forall u0 u1 u2 w0 w1 w2 : Real, w0 > 0 −> w1 < 0 −> w2 > 0 −> u0 ≤ 0 −> u1 ≥ 0 −> u2 ≤ 0 −> u0 · w0 + u1 · w1 + u2 · w2 = 0 −> u0 = 0 and u1 = 0 and u2 = 0`

It is enough to show 3 claims:

1. `u0 : Real, u1 : Real, u2 : Real, w0 : Real, w1 : Real, w2 : Real, 0 < w0 −> w1 < 0 −> 0 < w2 −> u0 ≤ 0 −> 0 ≤ u1 −> u2 ≤ 0 −> u0 · w0 + u1 · w1 + u2 · w2 = 0 −> u0 = 0`
2. `u0 : Real, u1 : Real, u2 : Real, w0 : Real, w1 : Real, w2 : Real, 0 < w0 −> w1 < 0 −> 0 < w2 −> u0 ≤ 0 −> 0 ≤ u1 −> u2 ≤ 0 −> u0 · w0 + u1 · w1 + u2 · w2 = 0 −> u1 = 0`
3. `u0 : Real, u1 : Real, u2 : Real, w0 : Real, w1 : Real, w2 : Real, 0 < w0 −> w1 < 0 −> 0 < w2 −> u0 ≤ 0 −> 0 ≤ u1 −> u2 ≤ 0 −> u0 · w0 + u1 · w1 + u2 · w2 = 0 −> u2 = 0`

### Claim 1: `u0 : Real, u1 : Real, u2 : Real, w0 : Real, w1 : Real, w2 : Real, 0 < w0 −> w1 < 0 −> 0 < w2 −> u0 ≤ 0 −> 0 ≤ u1 −> u2 ≤ 0 −> u0 · w0 + u1 · w1 + u2 · w2 = 0 −> u0 = 0`

- h1: `0 < w0`
- h2: `w1 < 0`
- h3: `0 < w2`
- h4: `(((u0 · w0) + (u1 · w1)) + (u2 · w2)) = 0`

#### 1. `u0 ≤ 0`: proven

1. suppose `u0 > 0`
2. fact 1: `w1·u0 < 0` (product of two inequalities)
3. fact 1 − u0·h2: `0 < 0`, contradiction

∎ uses h2; the laws weren't shown to be consistent

#### 2. `u0 ≥ 0`: proven

4. suppose `u0 < 0`
5. fact 1: `w0·u0 < 0` (product of two inequalities)
6. fact 1 + u1·h2 − u2·h3 − h4: `0 < 0`, contradiction

∎ uses h1, h2, h3, h4; the laws weren't shown to be consistent

### Claim 2: `u0 : Real, u1 : Real, u2 : Real, w0 : Real, w1 : Real, w2 : Real, 0 < w0 −> w1 < 0 −> 0 < w2 −> u0 ≤ 0 −> 0 ≤ u1 −> u2 ≤ 0 −> u0 · w0 + u1 · w1 + u2 · w2 = 0 −> u1 = 0`

- h1: `0 < w0`
- h2: `w1 < 0`
- h3: `0 < w2`
- h4: `(((u0 · w0) + (u1 · w1)) + (u2 · w2)) = 0`

#### 1. `u1 ≤ 0`: proven

1. suppose `u1 > 0`
2. fact 1: `w1·u1 < 0` (product of two inequalities)
3. fact 1 − u0·h1 − u2·h3 − h4: `0 < 0`, contradiction

∎ uses h1, h2, h3, h4; the laws weren't shown to be consistent

#### 2. `u1 ≥ 0`: proven

4. suppose `u1 < 0`
5. fact 1: `w0·u1 < 0` (product of two inequalities)
6. fact 1 + u1·h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

### Claim 3: `u0 : Real, u1 : Real, u2 : Real, w0 : Real, w1 : Real, w2 : Real, 0 < w0 −> w1 < 0 −> 0 < w2 −> u0 ≤ 0 −> 0 ≤ u1 −> u2 ≤ 0 −> u0 · w0 + u1 · w1 + u2 · w2 = 0 −> u2 = 0`

- h1: `0 < w0`
- h2: `w1 < 0`
- h3: `0 < w2`
- h4: `(((u0 · w0) + (u1 · w1)) + (u2 · w2)) = 0`

#### 1. `u2 ≤ 0`: proven

1. suppose `u2 > 0`
2. fact 1: `w0·u2 > 0` (product of two inequalities)
3. fact 1 − u2·h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

#### 2. `u2 ≥ 0`: proven

4. suppose `u2 < 0`
5. fact 1: `w2·u2 < 0` (product of two inequalities)
6. fact 1 − u0·h1 + u1·h2 − h4: `0 < 0`, contradiction

∎ uses h1, h2, h3, h4; the laws weren't shown to be consistent

## interp_n3: proven

`forall a0 a1 a2 a3 x0 x1 x2 x3 : Real, (x1 − x0) · (x2 − x0) · (x3 − x0) · (x2 − x1) · (x3 − x1) · (x3 − x2) · a0 = (a0 + a1 · x0 + a2 · x0² + a3 · x0³) · (x1 · x2 · x3 · (x2 − x1) · (x3 − x1) · (x3 − x2)) − (a0 + a1 · x1 + a2 · x1² + a3 · x1³) · (x0 · x2 · x3 · (x2 − x0) · (x3 − x0) · (x3 − x2)) + (a0 + a1 · x2 + a2 · x2² + a3 · x2³) · (x0 · x1 · x3 · (x1 − x0) · (x3 − x0) · (x3 − x1)) − (a0 + a1 · x3 + a2 · x3² + a3 · x3³) · (x0 · x1 · x2 · (x1 − x0) · (x2 − x0) · (x2 − x1))`

That is: `a0 : Real, a1 : Real, a2 : Real, a3 : Real, x0 : Real, x1 : Real, x2 : Real, x3 : Real, (x1 − x0) · (x2 − x0) · (x3 − x0) · (x2 − x1) · (x3 − x1) · (x3 − x2) · a0 = (a0 + a1 · x0 + a2 · x0² + a3 · x0³) · (x1 · x2 · x3 · (x2 − x1) · (x3 − x1) · (x3 − x2)) − (a0 + a1 · x1 + a2 · x1² + a3 · x1³) · (x0 · x2 · x3 · (x2 − x0) · (x3 − x0) · (x3 − x2)) + (a0 + a1 · x2 + a2 · x2² + a3 · x2³) · (x0 · x1 · x3 · (x1 − x0) · (x3 − x0) · (x3 − x1)) − (a0 + a1 · x3 + a2 · x3² + a3 · x3³) · (x0 · x1 · x2 · (x1 − x0) · (x2 − x0) · (x2 − x1))`

#### `equal (((((((x1 − x0) · (x2 − x0)) · (x3 − x0)) · (x2 − x1)) · (x3 − x1)) · (x3 − x2)) · a0) = (((((((a0 + (a1 · x0)) + (a2 · (x0)²)) + (a3 · (x0)³)) · (((((x1 · x2) · x3) · (x2 − x1)) · (x3 − x1)) · (x3 − x2))) − ((((a0 + (a1 · x1)) + (a2 · (x1)²)) + (a3 · (x1)³)) · (((((x0 · x2) · x3) · (x2 − x0)) · (x3 − x0)) · (x3 − x2)))) + ((((a0 + (a1 · x2)) + (a2 · (x2)²)) + (a3 · (x2)³)) · (((((x0 · x1) · x3) · (x1 − x0)) · (x3 − x0)) · (x3 − x1)))) − ((((a0 + (a1 · x3)) + (a2 · (x3)²)) + (a3 · (x3)³)) · (((((x0 · x1) · x2) · (x1 − x0)) · (x2 − x0)) · (x2 − x1))))`: proven

1. Both sides are the same:
   - `−a0·x0·x1²·x2³ + a0·x0·x1²·x3³ + a0·x0·x1³·x2² − a0·x0·x1³·x3² − a0·x0·x2²·x3³ + a0·x0·x2³·x3² + a0·x0²·x1·x2³ − a0·x0²·x1·x3³ − a0·x0²·x1³·x2 + a0·x0²·x1³·x3 + a0·x0²·x2·x3³ − a0·x0²·x2³·x3 − a0·x0³·x1·x2² + a0·x0³·x1·x3² + a0·x0³·x1²·x2 − a0·x0³·x1²·x3 − a0·x0³·x2·x3² + a0·x0³·x2²·x3 + a0·x1·x2²·x3³ − a0·x1·x2³·x3² − a0·x1²·x2·x3³ + a0·x1²·x2³·x3 + a0·x1³·x2·x3² − a0·x1³·x2²·x3 = −a0·x0·x1²·x2³ + a0·x0·x1²·x3³ + a0·x0·x1³·x2² − a0·x0·x1³·x3² − a0·x0·x2²·x3³ + a0·x0·x2³·x3² + a0·x0²·x1·x2³ − a0·x0²·x1·x3³ − a0·x0²·x1³·x2 + a0·x0²·x1³·x3 + a0·x0²·x2·x3³ − a0·x0²·x2³·x3 − a0·x0³·x1·x2² + a0·x0³·x1·x3² + a0·x0³·x1²·x2 − a0·x0³·x1²·x3 − a0·x0³·x2·x3² + a0·x0³·x2²·x3 + a0·x1·x2²·x3³ − a0·x1·x2³·x3² − a0·x1²·x2·x3³ + a0·x1²·x2³·x3 + a0·x1³·x2·x3² − a0·x1³·x2²·x3`

∎

## unique_n3: proven

`forall u0 u1 u2 u3 w0 w1 w2 w3 : Real, w0 > 0 −> w1 < 0 −> w2 > 0 −> w3 < 0 −> u0 ≤ 0 −> u1 ≥ 0 −> u2 ≤ 0 −> u3 ≥ 0 −> u0 · w0 + u1 · w1 + u2 · w2 + u3 · w3 = 0 −> u0 = 0 and u1 = 0 and u2 = 0 and u3 = 0`

It is enough to show 4 claims:

1. `u0 : Real, u1 : Real, u2 : Real, u3 : Real, w0 : Real, w1 : Real, w2 : Real, w3 : Real, 0 < w0 −> w1 < 0 −> 0 < w2 −> w3 < 0 −> u0 ≤ 0 −> 0 ≤ u1 −> u2 ≤ 0 −> 0 ≤ u3 −> u0 · w0 + u1 · w1 + u2 · w2 + u3 · w3 = 0 −> u0 = 0`
2. `u0 : Real, u1 : Real, u2 : Real, u3 : Real, w0 : Real, w1 : Real, w2 : Real, w3 : Real, 0 < w0 −> w1 < 0 −> 0 < w2 −> w3 < 0 −> u0 ≤ 0 −> 0 ≤ u1 −> u2 ≤ 0 −> 0 ≤ u3 −> u0 · w0 + u1 · w1 + u2 · w2 + u3 · w3 = 0 −> u1 = 0`
3. `u0 : Real, u1 : Real, u2 : Real, u3 : Real, w0 : Real, w1 : Real, w2 : Real, w3 : Real, 0 < w0 −> w1 < 0 −> 0 < w2 −> w3 < 0 −> u0 ≤ 0 −> 0 ≤ u1 −> u2 ≤ 0 −> 0 ≤ u3 −> u0 · w0 + u1 · w1 + u2 · w2 + u3 · w3 = 0 −> u2 = 0`
4. `u0 : Real, u1 : Real, u2 : Real, u3 : Real, w0 : Real, w1 : Real, w2 : Real, w3 : Real, 0 < w0 −> w1 < 0 −> 0 < w2 −> w3 < 0 −> u0 ≤ 0 −> 0 ≤ u1 −> u2 ≤ 0 −> 0 ≤ u3 −> u0 · w0 + u1 · w1 + u2 · w2 + u3 · w3 = 0 −> u3 = 0`

### Claim 1: `u0 : Real, u1 : Real, u2 : Real, u3 : Real, w0 : Real, w1 : Real, w2 : Real, w3 : Real, 0 < w0 −> w1 < 0 −> 0 < w2 −> w3 < 0 −> u0 ≤ 0 −> 0 ≤ u1 −> u2 ≤ 0 −> 0 ≤ u3 −> u0 · w0 + u1 · w1 + u2 · w2 + u3 · w3 = 0 −> u0 = 0`

- h1: `0 < w0`
- h2: `w1 < 0`
- h3: `0 < w2`
- h4: `w3 < 0`
- h5: `((((u0 · w0) + (u1 · w1)) + (u2 · w2)) + (u3 · w3)) = 0`

#### 1. `u0 ≤ 0`: proven

1. suppose `u0 > 0`
2. fact 1: `w1·u0 < 0` (product of two inequalities)
3. fact 1 − u0·h2: `0 < 0`, contradiction

∎ uses h2; the laws weren't shown to be consistent

#### 2. `u0 ≥ 0`: proven

4. suppose `u0 < 0`
5. fact 1: `w0·u0 < 0` (product of two inequalities)
6. fact 1 + u1·h2 − u2·h3 + u3·h4 − h5: `0 < 0`, contradiction

∎ uses h1, h2, h3, h4, h5; the laws weren't shown to be consistent

### Claim 2: `u0 : Real, u1 : Real, u2 : Real, u3 : Real, w0 : Real, w1 : Real, w2 : Real, w3 : Real, 0 < w0 −> w1 < 0 −> 0 < w2 −> w3 < 0 −> u0 ≤ 0 −> 0 ≤ u1 −> u2 ≤ 0 −> 0 ≤ u3 −> u0 · w0 + u1 · w1 + u2 · w2 + u3 · w3 = 0 −> u1 = 0`

- h1: `0 < w0`
- h2: `w1 < 0`
- h3: `0 < w2`
- h4: `w3 < 0`
- h5: `((((u0 · w0) + (u1 · w1)) + (u2 · w2)) + (u3 · w3)) = 0`

#### 1. `u1 ≤ 0`: proven

1. suppose `u1 > 0`
2. fact 1: `w1·u1 < 0` (product of two inequalities)
3. fact 1 − u0·h1 − u2·h3 + u3·h4 − h5: `0 < 0`, contradiction

∎ uses h1, h2, h3, h4, h5; the laws weren't shown to be consistent

#### 2. `u1 ≥ 0`: proven

4. suppose `u1 < 0`
5. fact 1: `w0·u1 < 0` (product of two inequalities)
6. fact 1 + u1·h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

### Claim 3: `u0 : Real, u1 : Real, u2 : Real, u3 : Real, w0 : Real, w1 : Real, w2 : Real, w3 : Real, 0 < w0 −> w1 < 0 −> 0 < w2 −> w3 < 0 −> u0 ≤ 0 −> 0 ≤ u1 −> u2 ≤ 0 −> 0 ≤ u3 −> u0 · w0 + u1 · w1 + u2 · w2 + u3 · w3 = 0 −> u2 = 0`

- h1: `0 < w0`
- h2: `w1 < 0`
- h3: `0 < w2`
- h4: `w3 < 0`
- h5: `((((u0 · w0) + (u1 · w1)) + (u2 · w2)) + (u3 · w3)) = 0`

#### 1. `u2 ≤ 0`: proven

1. suppose `u2 > 0`
2. fact 1: `w0·u2 > 0` (product of two inequalities)
3. fact 1 − u2·h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

#### 2. `u2 ≥ 0`: proven

4. suppose `u2 < 0`
5. fact 1: `w2·u2 < 0` (product of two inequalities)
6. fact 1 − u0·h1 + u1·h2 + u3·h4 − h5: `0 < 0`, contradiction

∎ uses h1, h2, h3, h4, h5; the laws weren't shown to be consistent

### Claim 4: `u0 : Real, u1 : Real, u2 : Real, u3 : Real, w0 : Real, w1 : Real, w2 : Real, w3 : Real, 0 < w0 −> w1 < 0 −> 0 < w2 −> w3 < 0 −> u0 ≤ 0 −> 0 ≤ u1 −> u2 ≤ 0 −> 0 ≤ u3 −> u0 · w0 + u1 · w1 + u2 · w2 + u3 · w3 = 0 −> u3 = 0`

- h1: `0 < w0`
- h2: `w1 < 0`
- h3: `0 < w2`
- h4: `w3 < 0`
- h5: `((((u0 · w0) + (u1 · w1)) + (u2 · w2)) + (u3 · w3)) = 0`

#### 1. `u3 ≤ 0`: proven

1. suppose `u3 > 0`
2. fact 1: `w3·u3 < 0` (product of two inequalities)
3. fact 1 − u0·h1 + u1·h2 − u2·h3 − h5: `0 < 0`, contradiction

∎ uses h1, h2, h3, h4, h5; the laws weren't shown to be consistent

#### 2. `u3 ≥ 0`: proven

4. suppose `u3 < 0`
5. fact 1: `w0·u3 < 0` (product of two inequalities)
6. fact 1 + u3·h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

---

- interp_n1: accepted by the kernel (world.py), 1 answers
-   outside the kernel: that these statements mean what the question says (identities.py)
-   outside the kernel: that i^2 = -1, and exp(i*x) = cos(x) + i*sin(x)
- weights_sign_n1: accepted by the kernel (world.py), 2 answers
- unique_n1: accepted by the kernel (world.py), 2 answers
- interp_n2: accepted by the kernel (world.py), 1 answers
-   outside the kernel: that these statements mean what the question says (identities.py)
-   outside the kernel: that i^2 = -1, and exp(i*x) = cos(x) + i*sin(x)
- weights_sign_n2: accepted by the kernel (world.py), 3 answers
- unique_n2: accepted by the kernel (world.py), 3 answers
- interp_n3: accepted by the kernel (world.py), 1 answers
-   outside the kernel: that these statements mean what the question says (identities.py)
-   outside the kernel: that i^2 = -1, and exp(i*x) = cos(x) + i*sin(x)
- unique_n3: accepted by the kernel (world.py), 4 answers
- checked by Lean 4.36.0, independently, without sorry: 26 theorems accepted
- `answer.proof.json` is the answer as it was saved.
