# question

## rec_pair_term: proven

`forall n k i j p v : Real, 2 · (n − i) · ((k + 2 · (n − i)) · p) · v + ((k + 2 · (n − i)) · p) · (k − j) · v = (2 · n + k − 2 · i − j) · (2 · n + k − 2 · i) · p · v`

That is: `n : Real, k : Real, i : Real, j : Real, p : Real, v : Real, 2 · (n − i) · ((k + 2 · (n − i)) · p) · v + (k + 2 · (n − i)) · p · (k − j) · v = (2 · n + k − 2 · i − j) · (2 · n + k − 2 · i) · p · v`

#### `equal ((((2 · (n − i_)) · ((k + (2 · (n − i_))) · p)) · v) + ((((k + (2 · (n − i_))) · p) · (k − j)) · v)) = (((((((2 · n) + k) − (2 · i_)) − j) · (((2 · n) + k) − (2 · i_))) · p) · v)`: proven

1. Both sides are the same:
   - `2·i_·j·p·v − 4·i_·k·p·v − 8·i_·n·p·v + 4·i_²·p·v − j·k·p·v − 2·j·n·p·v + 4·k·n·p·v + k²·p·v + 4·n²·p·v = 2·i_·j·p·v − 4·i_·k·p·v − 8·i_·n·p·v + 4·i_²·p·v − j·k·p·v − 2·j·n·p·v + 4·k·n·p·v + k²·p·v + 4·n²·p·v`

∎

## rec_diagonal: proven

`forall N r : Real, N² − (N − 2 · r)² = 4 · r · (N − r)`

That is: `N : Real, r : Real, N² − (N − 2 · r)² = 4 · r · (N − r)`

#### `equal ((N)² − ((N − (2 · r)))²) = ((4 · r) · (N − r))`: proven

1. Both sides are the same:
   - `4·N·r − 4·r² = 4·N·r − 4·r²`

∎

## rec_step_pos: proven

`forall r gap k : Real, r ≥ 1 −> gap ≥ 0 −> k ≥ 1 −> 4 · r · (r + 2 · gap + k) > 0`

That is: `r : Real, gap : Real, k : Real, 1 ≤ r −> 0 ≤ gap −> 1 ≤ k −> 0 < 4 · r · (r + 2 · gap + k)`

#### 1. `0 < ((4 · r) · ((r + (2 · gap)) + k))`: proven

1. suppose `4·r·(r + 2·gap + k) ≤ 0`
2. `4·r·(r + 2·gap + k) ≥ 8`, contradicts 1

∎

## rec_level_vk: proven

`forall N k Q0 L vk : Real, N² · L + (k · Q0)² · vk = 0 −> N² · L = k² · Q0² · (−vk)`

That is: `N : Real, k : Real, Q0 : Real, L : Real, vk : Real, N² · L + (k · Q0)² · vk = 0 −> N² · L = k² · Q0² · −vk`

- h1: `(((N)² · L) + (((k · Q0))² · vk)) = 0`

#### 1. `((N)² · L) ≤ (((k)² · (Q0)²) · (−vk))`: proven

1. suppose `N²·L + k²·Q0²·vk > 0`
2. (1) + h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

#### 2. `((N)² · L) ≥ (((k)² · (Q0)²) · (−vk))`: proven

3. suppose `N²·L + k²·Q0²·vk < 0`
4. (3) − h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

## rec_vk_neg: proven

`forall N k Q0 L vk : Real, N > 0 −> k > 0 −> Q0 != 0 −> L > 0 −> N² · L = k² · Q0² · (−vk) −> vk < 0`

It is enough to show 2 claims:

1. `N : Real, k : Real, Q0 : Real, L : Real, vk : Real, 0 < N −> 0 < k −> Q0 < 0 −> 0 < L −> N² · L = k² · Q0² · −vk −> vk < 0`
2. `N : Real, k : Real, Q0 : Real, L : Real, vk : Real, 0 < N −> 0 < k −> 0 < Q0 −> 0 < L −> N² · L = k² · Q0² · −vk −> vk < 0`

### Claim 1: `N : Real, k : Real, Q0 : Real, L : Real, vk : Real, 0 < N −> 0 < k −> Q0 < 0 −> 0 < L −> N² · L = k² · Q0² · −vk −> vk < 0`

- h1: `0 < N`
- h4: `0 < L`
- h5: `((N)² · L) = (((k)² · (Q0)²) · (−vk))`

#### 1. `vk < 0`: proven

1. suppose `vk ≥ 0`
2. fact 1: `N² > 0` (product of two inequalities)
3. fact 1: `N²·L > 0` (product of two inequalities)
4. Q0²·k²·(1) + fact 1 + h5: `0 < 0`, contradiction

∎ uses h1, h4, h5; the laws weren't shown to be consistent

### Claim 2: `N : Real, k : Real, Q0 : Real, L : Real, vk : Real, 0 < N −> 0 < k −> 0 < Q0 −> 0 < L −> N² · L = k² · Q0² · −vk −> vk < 0`

- h1: `0 < N`
- h4: `0 < L`
- h5: `((N)² · L) = (((k)² · (Q0)²) · (−vk))`

#### 1. `vk < 0`: proven

1. suppose `vk ≥ 0`
2. fact 1: `N² > 0` (product of two inequalities)
3. fact 1: `N²·L > 0` (product of two inequalities)
4. Q0²·k²·(1) + fact 1 + h5: `0 < 0`, contradiction

∎ uses h1, h4, h5; the laws weren't shown to be consistent

## diff_modulus_sq: proven

`forall c s t : Real, c² + s² = 1 −> t = (1 − c) / 2 −> (c − 1)² + s² = 4 · t`

That is: `c : Real, s : Real, t : Real, c² + s² = 1 −> t = (1 − c) / 2 −> (c − 1)² + s² = 4 · t`

- h1: `((c)² + (s)²) = 1`
- h2: `t_ = ((1 − c) / 2)`

#### 1. `(((c − 1))² + (s)²) ≤ (4 · t_)`: proven

1. suppose `4·t_ < (c − 1)² + s²`
2. (1) + h1 − 4·h2: `0 < 0`, contradiction

∎ uses h1, h2; the laws weren't shown to be consistent

#### 2. `(((c − 1))² + (s)²) ≥ (4 · t_)`: proven

3. suppose `(c − 1)² + s² < 4·t_`
4. (3) − h1 + 4·h2: `0 < 0`, contradiction

∎ uses h1, h2; the laws weren't shown to be consistent

## cheb_t2: proven

`forall c t : Real, c = 1 − 2 · t −> 2 · c² − 1 = 1 − 8 · t + 8 · t²`

That is: `c : Real, t : Real, c = 1 − 2 · t −> 2 · c² − 1 = 1 − 8 · t + 8 · t²`

- h1: `c = (1 − (2 · t_))`

#### 1. `((2 · (c)²) − 1) ≤ ((1 − (8 · t_)) + (8 · (t_)²))`: proven

1. suppose `1 + 1 + 8·t_² < 2·c² + 8·t_`
2. (1) + 2·h1 + 2·c·h1 − 4·t_·h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

#### 2. `((2 · (c)²) − 1) ≥ ((1 − (8 · t_)) + (8 · (t_)²))`: proven

3. suppose `2·c² + 8·t_ < 1 + 1 + 8·t_²`
4. (3) − 2·h1 − 2·c·h1 + 4·t_·h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

## cheb_t3: proven

`forall c t : Real, c = 1 − 2 · t −> 4 · c³ − 3 · c = 1 − 18 · t + 48 · t² − 32 · t³`

That is: `c : Real, t : Real, c = 1 − 2 · t −> 4 · c³ − 3 · c = 1 − 18 · t + 48 · t² − 32 · t³`

- h1: `c = (1 − (2 · t_))`

#### 1. `((4 · (c)³) − (3 · c)) ≤ (((1 − (18 · t_)) + (48 · (t_)²)) − (32 · (t_)³))`: proven

1. suppose `3·c + 1 + 48·t_² < 4·c³ + 18·t_ + 32·t_³`
2. (1) + h1 + 4·c·h1 − 16·t_·h1 + 4·c²·h1 − 8·c·t_·h1 + 16·t_²·h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

#### 2. `((4 · (c)³) − (3 · c)) ≥ (((1 − (18 · t_)) + (48 · (t_)²)) − (32 · (t_)³))`: proven

3. suppose `4·c³ + 18·t_ + 32·t_³ < 3·c + 1 + 48·t_²`
4. (3) − h1 − 4·c·h1 + 16·t_·h1 − 4·c²·h1 + 8·c·t_·h1 − 16·t_²·h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

## cheb_t4: proven

`forall c t : Real, c = 1 − 2 · t −> 8 · c⁴ − 8 · c² + 1 = 1 − 32 · t + 160 · t² − 256 · t³ + 128 · t⁴`

That is: `c : Real, t : Real, c = 1 − 2 · t −> 8 · c⁴ − 8 · c² + 1 = 1 − 32 · t + 160 · t² − 256 · t³ + 128 · t⁴`

- h1: `c = (1 − (2 · t_))`

#### 1. `(((8 · (c)⁴) − (8 · (c)²)) + 1) ≤ ((((1 − (32 · t_)) + (160 · (t_)²)) − (256 · (t_)³)) + (128 · (t_)⁴))`: proven

1. suppose `8·c² + 1 + 160·t_² + 128·t_⁴ < 8·c⁴ + 1 + 32·t_ + 256·t_³`
2. (1) − 32·t_·h1 + 8·c²·h1 − 32·c·t_·h1 + 96·t_²·h1 + 8·c³·h1 − 16·c²·t_·h1 + 32·c·t_²·h1 − 64·t_³·h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

#### 2. `(((8 · (c)⁴) − (8 · (c)²)) + 1) ≥ ((((1 − (32 · t_)) + (160 · (t_)²)) − (256 · (t_)³)) + (128 · (t_)⁴))`: proven

3. suppose `8·c⁴ + 1 + 32·t_ + 256·t_³ < 8·c² + 1 + 160·t_² + 128·t_⁴`
4. (3) + 32·t_·h1 − 8·c²·h1 + 32·c·t_·h1 − 96·t_²·h1 − 8·c³·h1 + 16·c²·t_·h1 − 32·c·t_²·h1 + 64·t_³·h1: `0 < 0`, contradiction

∎ uses h1; the laws weren't shown to be consistent

## rem_deriv_id: proven

`forall Fp W D Dp H Hp Rp : Real, Fp = W · D −> Fp = 2 · D · Dp · H + D² · Hp + Rp −> Rp = D · (W − 2 · Dp · H − D · Hp)`

That is: `Fp : Real, W : Real, D : Real, Dp : Real, H : Real, Hp : Real, Rp : Real, Fp = W · D −> Fp = 2 · D · Dp · H + D² · Hp + Rp −> Rp = D · (W − 2 · Dp · H − D · Hp)`

- h1: `Fp = (W · D_)`
- h2: `Fp = (((((2 · D_) · Dp) · H) + ((D_)² · Hp)) + Rp)`

#### 1. `Rp ≤ (D_ · ((W − ((2 · Dp) · H)) − (D_ · Hp)))`: proven

1. suppose `D_·(W − 2·Dp·H − D_·Hp) < Rp`
2. (1) + h1 − h2: `0 < 0`, contradiction

∎ uses h1, h2; the laws weren't shown to be consistent

#### 2. `Rp ≥ (D_ · ((W − ((2 · Dp) · H)) − (D_ · Hp)))`: proven

3. suppose `Rp < D_·(W − 2·Dp·H − D_·Hp)`
4. (3) − h1 + h2: `0 < 0`, contradiction

∎ uses h1, h2; the laws weren't shown to be consistent

---

- rec_pair_term: accepted by the kernel (world.py), 1 answers
-   outside the kernel: that these statements mean what the question says (identities.py)
-   outside the kernel: that i^2 = -1, and exp(i*x) = cos(x) + i*sin(x)
- rec_diagonal: accepted by the kernel (world.py), 1 answers
-   outside the kernel: that these statements mean what the question says (identities.py)
-   outside the kernel: that i^2 = -1, and exp(i*x) = cos(x) + i*sin(x)
- rec_step_pos: accepted by the kernel (world.py), 1 answers
- rec_level_vk: accepted by the kernel (world.py), 1 answers
- rec_vk_neg: accepted by the kernel (world.py), 2 answers
- diff_modulus_sq: accepted by the kernel (world.py), 1 answers
- cheb_t2: accepted by the kernel (world.py), 1 answers
- cheb_t3: accepted by the kernel (world.py), 1 answers
- cheb_t4: accepted by the kernel (world.py), 1 answers
- rem_deriv_id: accepted by the kernel (world.py), 1 answers
- checked by Lean 4.36.0, independently, without sorry: 17 theorems accepted
- `answer.proof.json` is the answer as it was saved.
