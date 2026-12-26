# question

## dist_minus: proven

`forall k kp sn cn dn : Real, cn² + sn² = 1 −> dn² + k² · sn² = 1 −> k² + kp² = 1 −> (dn² − cn)² + (k · kp · sn²)² = dn² · (1 − cn)²`

That is: `k : Real, kp : Real, sn : Real, cn : Real, dn : Real, cn² + sn² = 1 −> dn² + k² · sn² = 1 −> k² + kp² = 1 −> (dn² − cn)² + (k · kp · sn²)² = dn² · (1 − cn)²`

- h1: `((cn)² + (sn)²) = 1`
- h2: `((dn)² + ((k)² · (sn)²)) = 1`
- h3: `((k)² + (kp)²) = 1`

#### 1. `((((dn)² − cn))² + (((k · kp) · (sn)²))²) ≤ ((dn)² · ((1 − cn))²)`: proven

1. suppose `dn²·(1 − cn)² < (dn² − cn)² + (k·kp·sn²)²`
2. (1) + k⁴·sn²·h1 + k²·kp²·sn²·h1 + dn²·h2 − cn²·k²·h2 − cn²·kp²·h2 − k²·sn²·h2 − cn²·h3 + cn²·dn²·h3 + k²·sn²·h3: `0 < 0`, contradiction

∎ uses h1, h2, h3; the laws weren't shown to be consistent

#### 2. `((((dn)² − cn))² + (((k · kp) · (sn)²))²) ≥ ((dn)² · ((1 − cn))²)`: proven

3. suppose `(dn² − cn)² + (k·kp·sn²)² < dn²·(1 − cn)²`
4. (3) − k⁴·sn²·h1 − k²·kp²·sn²·h1 − dn²·h2 + cn²·k²·h2 + cn²·kp²·h2 + k²·sn²·h2 + cn²·h3 − cn²·dn²·h3 − k²·sn²·h3: `0 < 0`, contradiction

∎ uses h1, h2, h3; the laws weren't shown to be consistent

## dist_plus: proven

`forall k kp sn cn dn : Real, cn² + sn² = 1 −> dn² + k² · sn² = 1 −> k² + kp² = 1 −> (dn² + cn)² + (k · kp · sn²)² = dn² · (1 + cn)²`

That is: `k : Real, kp : Real, sn : Real, cn : Real, dn : Real, cn² + sn² = 1 −> dn² + k² · sn² = 1 −> k² + kp² = 1 −> (dn² + cn)² + (k · kp · sn²)² = dn² · (1 + cn)²`

- h1: `((cn)² + (sn)²) = 1`
- h2: `((dn)² + ((k)² · (sn)²)) = 1`
- h3: `((k)² + (kp)²) = 1`

#### 1. `((((dn)² + cn))² + (((k · kp) · (sn)²))²) ≤ ((dn)² · ((1 + cn))²)`: proven

1. suppose `dn²·(1 + cn)² < (dn² + cn)² + (k·kp·sn²)²`
2. (1) + k⁴·sn²·h1 + k²·kp²·sn²·h1 + dn²·h2 − cn²·k²·h2 − cn²·kp²·h2 − k²·sn²·h2 − cn²·h3 + cn²·dn²·h3 + k²·sn²·h3: `0 < 0`, contradiction

∎ uses h1, h2, h3; the laws weren't shown to be consistent

#### 2. `((((dn)² + cn))² + (((k · kp) · (sn)²))²) ≥ ((dn)² · ((1 + cn))²)`: proven

3. suppose `(dn² + cn)² + (k·kp·sn²)² < dn²·(1 + cn)²`
4. (3) − k⁴·sn²·h1 − k²·kp²·sn²·h1 − dn²·h2 + cn²·k²·h2 + cn²·kp²·h2 + k²·sn²·h2 + cn²·h3 − cn²·dn²·h3 − k²·sn²·h3: `0 < 0`, contradiction

∎ uses h1, h2, h3; the laws weren't shown to be consistent

## modulus_recovery: proven

`forall k sn cn dn Rp Rm : Real, cn² + sn² = 1 −> dn² + k² · sn² = 1 −> dn · Rp = 1 − cn −> dn · Rm = 1 + cn −> dn != 0 −> (Rp + Rm)² − 4 = 4 · k² · Rp · Rm`

It is enough to show 2 claims:

1. `k : Real, sn : Real, cn : Real, dn : Real, Rp : Real, Rm : Real, cn² + sn² = 1 −> dn² + k² · sn² = 1 −> dn · Rp = 1 − cn −> dn · Rm = 1 + cn −> dn < 0 −> (Rp + Rm)² − 4 = 4 · k² · Rp · Rm`
2. `k : Real, sn : Real, cn : Real, dn : Real, Rp : Real, Rm : Real, cn² + sn² = 1 −> dn² + k² · sn² = 1 −> dn · Rp = 1 − cn −> dn · Rm = 1 + cn −> 0 < dn −> (Rp + Rm)² − 4 = 4 · k² · Rp · Rm`

### Claim 1: `k : Real, sn : Real, cn : Real, dn : Real, Rp : Real, Rm : Real, cn² + sn² = 1 −> dn² + k² · sn² = 1 −> dn · Rp = 1 − cn −> dn · Rm = 1 + cn −> dn < 0 −> (Rp + Rm)² − 4 = 4 · k² · Rp · Rm`

- h1: `((cn)² + (sn)²) = 1`
- h2: `((dn)² + ((k)² · (sn)²)) = 1`
- h3: `(dn · Rp) = (1 − cn)`
- h4: `(dn · Rm) = (1 + cn)`

#### 1. `(((Rp + Rm))² − 4) ≤ (((4 · (k)²) · Rp) · Rm)`: proven

1. suppose `4 + 4·k²·Rp·Rm < (Rp + Rm)²`
2. (1) + (2·Rm·Rp·k² + Rm²·k² + Rp²·k²)·h1 + (−2·Rm·Rp − Rm² − Rp²)·h2 + (−Rm·Rp·cn·k² − Rm²·cn·k² + Rm·Rp·k² − Rm²·k² + Rm·dn + Rp·dn + 2)·h3 + (Rm·Rp·cn·k² + Rp²·cn·k² + Rm·Rp·k² − Rp²·k² + Rm·dn + Rp·dn + 2)·h4: `0 < 0`, contradiction

∎ uses h1, h2, h3, h4; the laws are consistent, e.g. `sn = 0, cn = −1, k = 0, dn = −1, Rp = −2, Rm = 0`

#### 2. `(((Rp + Rm))² − 4) ≥ (((4 · (k)²) · Rp) · Rm)`: proven

3. suppose `(Rp + Rm)² < 4 + 4·k²·Rp·Rm`
4. (3) + (−2·Rm·Rp·k² − Rm²·k² − Rp²·k²)·h1 + (2·Rm·Rp + Rm² + Rp²)·h2 + (Rm·Rp·cn·k² + Rm²·cn·k² − Rm·Rp·k² + Rm²·k² − Rm·dn − Rp·dn − 2)·h3 + (−Rm·Rp·cn·k² − Rp²·cn·k² − Rm·Rp·k² + Rp²·k² − Rm·dn − Rp·dn − 2)·h4: `0 < 0`, contradiction

∎ uses h1, h2, h3, h4; the laws are consistent, e.g. `sn = 0, cn = −1, k = 0, dn = −1, Rp = −2, Rm = 0`

### Claim 2: `k : Real, sn : Real, cn : Real, dn : Real, Rp : Real, Rm : Real, cn² + sn² = 1 −> dn² + k² · sn² = 1 −> dn · Rp = 1 − cn −> dn · Rm = 1 + cn −> 0 < dn −> (Rp + Rm)² − 4 = 4 · k² · Rp · Rm`

- h1: `((cn)² + (sn)²) = 1`
- h2: `((dn)² + ((k)² · (sn)²)) = 1`
- h3: `(dn · Rp) = (1 − cn)`
- h4: `(dn · Rm) = (1 + cn)`

#### 1. `(((Rp + Rm))² − 4) ≤ (((4 · (k)²) · Rp) · Rm)`: proven

1. suppose `4 + 4·k²·Rp·Rm < (Rp + Rm)²`
2. (1) + (2·Rm·Rp·k² + Rm²·k² + Rp²·k²)·h1 + (−2·Rm·Rp − Rm² − Rp²)·h2 + (−Rm·Rp·cn·k² − Rm²·cn·k² + Rm·Rp·k² − Rm²·k² + Rm·dn + Rp·dn + 2)·h3 + (Rm·Rp·cn·k² + Rp²·cn·k² + Rm·Rp·k² − Rp²·k² + Rm·dn + Rp·dn + 2)·h4: `0 < 0`, contradiction

∎ uses h1, h2, h3, h4; the laws are consistent, e.g. `sn = 0, cn = −1, k = 0, dn = 1, Rp = 2, Rm = 0`

#### 2. `(((Rp + Rm))² − 4) ≥ (((4 · (k)²) · Rp) · Rm)`: proven

3. suppose `(Rp + Rm)² < 4 + 4·k²·Rp·Rm`
4. (3) + (−2·Rm·Rp·k² − Rm²·k² − Rp²·k²)·h1 + (2·Rm·Rp + Rm² + Rp²)·h2 + (Rm·Rp·cn·k² + Rm²·cn·k² − Rm·Rp·k² + Rm²·k² − Rm·dn − Rp·dn − 2)·h3 + (−Rm·Rp·cn·k² − Rp²·cn·k² − Rm·Rp·k² + Rp²·k² − Rm·dn − Rp·dn − 2)·h4: `0 < 0`, contradiction

∎ uses h1, h2, h3, h4; the laws are consistent, e.g. `sn = 0, cn = −1, k = 0, dn = 1, Rp = 2, Rm = 0`

## taylor_double_zero: proven

`forall G v0 z2 M : Real, (−G) · v0² = 1 −> 2 · z2 = M · v0 −> 4 · (−G) · z2² = M²`

That is: `G : Real, v0 : Real, z2 : Real, M : Real, −G · v0² = 1 −> 2 · z2 = M · v0 −> 4 · −G · z2² = M²`

- h1: `((−G) · (v0)²) = 1`
- h2: `(2 · z2) = (M · v0)`

#### 1. `((4 · (−G)) · (z2)²) ≤ (M)²`: proven

1. suppose `4·G·z2² + M² < 0`
2. (1) + M²·h1 − 2·G·z2·h2 − G·M·v0·h2: `0 < 0`, contradiction

∎ uses h1, h2; the laws weren't shown to be consistent

#### 2. `((4 · (−G)) · (z2)²) ≥ (M)²`: proven

3. suppose `4·G·z2² + M² > 0`
4. (3) − M²·h1 + 2·G·z2·h2 + G·M·v0·h2: `0 < 0`, contradiction

∎ uses h1, h2; the laws weren't shown to be consistent

## taylor_quadruple_zero: proven

`forall G u0 z4 M : Real, 2 · z4 = (−G) · u0² −> 4 · z4 = M · u0 −> z4 != 0 −> 8 · (−G) · z4 = M²`

It is enough to show 2 claims:

1. `G : Real, u0 : Real, z4 : Real, M : Real, 2 · z4 = −G · u0² −> 4 · z4 = M · u0 −> z4 < 0 −> 8 · −G · z4 = M²`
2. `G : Real, u0 : Real, z4 : Real, M : Real, 2 · z4 = −G · u0² −> 4 · z4 = M · u0 −> 0 < z4 −> 8 · −G · z4 = M²`

### Claim 1: `G : Real, u0 : Real, z4 : Real, M : Real, 2 · z4 = −G · u0² −> 4 · z4 = M · u0 −> z4 < 0 −> 8 · −G · z4 = M²`

- h1: `(2 · z4) = ((−G) · (u0)²)`
- h2: `(4 · z4) = (M · u0)`
- h3: `z4 < 0`

#### 1. `((8 · (−G)) · z4) ≤ (M)²`: proven

1. suppose `8·G·z4 + M² < 0`
2. fact 1: `z4·(−8·G·z4 − M²) < 0` (product of two inequalities)
3. fact 1 + 0.5·M²·h1 + 2·G·z4·h2 + 0.5·G·M·u0·h2: `0 < 0`, contradiction

∎ uses h1, h2, h3; the laws weren't shown to be consistent

#### 2. `((8 · (−G)) · z4) ≥ (M)²`: proven

4. suppose `8·G·z4 + M² > 0`
5. fact 1: `z4·(−8·G·z4 − M²) > 0` (product of two inequalities)
6. fact 1 − 0.5·M²·h1 − 2·G·z4·h2 − 0.5·G·M·u0·h2: `0 < 0`, contradiction

∎ uses h1, h2, h3; the laws weren't shown to be consistent

### Claim 2: `G : Real, u0 : Real, z4 : Real, M : Real, 2 · z4 = −G · u0² −> 4 · z4 = M · u0 −> 0 < z4 −> 8 · −G · z4 = M²`

- h1: `(2 · z4) = ((−G) · (u0)²)`
- h2: `(4 · z4) = (M · u0)`
- h3: `0 < z4`

#### 1. `((8 · (−G)) · z4) ≤ (M)²`: proven

1. suppose `8·G·z4 + M² < 0`
2. fact 1: `z4·(−8·G·z4 − M²) > 0` (product of two inequalities)
3. fact 1 − 0.5·M²·h1 − 2·G·z4·h2 − 0.5·G·M·u0·h2: `0 < 0`, contradiction

∎ uses h1, h2, h3; the laws weren't shown to be consistent

#### 2. `((8 · (−G)) · z4) ≥ (M)²`: proven

4. suppose `8·G·z4 + M² > 0`
5. fact 1: `z4·(−8·G·z4 − M²) < 0` (product of two inequalities)
6. fact 1 + 0.5·M²·h1 + 2·G·z4·h2 + 0.5·G·M·u0·h2: `0 < 0`, contradiction

∎ uses h1, h2, h3; the laws weren't shown to be consistent

## order8_class2_n1_id: proven

`forall t : Real, 3125 · t⁴ · (1 − t) − 256 = −(5 · t − 4)² · (125 · t³ + 75 · t² + 40 · t + 16)`

That is: `t : Real, 3125 · t⁴ · (1 − t) − 256 = −(5 · t − 4)² · (125 · t³ + 75 · t² + 40 · t + 16)`

#### `equal (((3125 · (t_)⁴) · (1 − t_)) − 256) = ((−(((5 · t_) − 4))²) · ((((125 · (t_)³) + (75 · (t_)²)) + (40 · t_)) + 16))`: proven

1. Both sides are the same:
   - `−3125·t_⁵ + 3125·t_⁴ − 256 = −3125·t_⁵ + 3125·t_⁴ − 256`

∎

## order8_class2_n1_bound: proven

`forall t in [0, 1], 125 · t³ + 75 · t² + 40 · t + 16 > 0`

That is: `t : Real, 0 ≤ t −> t ≤ 1 −> 0 < 125 · t³ + 75 · t² + 40 · t + 16`

#### 1. `0 < ((((125 · (t_)³) + (75 · (t_)²)) + (40 · t_)) + 16)`: proven

1. suppose `125·t_³ + 75·t_² + 40·t_ + 16 ≤ 0`
2. `125·t_³ + 75·t_² + 40·t_ + 16 ≥ 16`, contradicts 1

∎

## order8_class2_n1_peak: proven

`3125 · (4/5)⁴ · (1 − 4/5) = 256`

That is: `3125 · (4 / 5)⁴ · (1 − 4 / 5) = 256`

#### `equal ((3125 · ((4 / 5))⁴) · (1 − (4 / 5))) = 256`: proven

1. Both sides are the same:
   - `256 = 256`

∎

---

- dist_minus: accepted by the kernel (world.py), 1 answers
- dist_plus: accepted by the kernel (world.py), 1 answers
- modulus_recovery: accepted by the kernel (world.py), 2 answers
- taylor_double_zero: accepted by the kernel (world.py), 1 answers
- taylor_quadruple_zero: accepted by the kernel (world.py), 2 answers
- order8_class2_n1_id: accepted by the kernel (world.py), 1 answers
-   outside the kernel: that these statements mean what the question says (identities.py)
-   outside the kernel: that i^2 = -1, and exp(i*x) = cos(x) + i*sin(x)
- order8_class2_n1_bound: accepted by the kernel (world.py), 1 answers
- order8_class2_n1_peak: accepted by the kernel (world.py), 1 answers
-   outside the kernel: that these statements mean what the question says (identities.py)
-   outside the kernel: that i^2 = -1, and exp(i*x) = cos(x) + i*sin(x)
- checked by Lean 4.36.0, independently, without sorry: 17 theorems accepted
- `answer.proof.json` is the answer as it was saved.
