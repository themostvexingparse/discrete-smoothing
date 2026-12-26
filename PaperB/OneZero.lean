import PaperB.Setup

/-!
# Paper B, Section 5: one free zero, equation (5.1)

Paper B, Section 5: `m = 1`, `e = 0`, `Q = t - c`, `N = k + h`. *The free critical point of `F = t^k (t - c)^h` is
`x = kc/N`, and `D = N(t - x)`, so `R_Q = F(x)` and the condition `H(1) = 0` is `F(1) = F(x)`. Substituting `c = Nx/k`:
`h^h x^N = (Nx - k)^h`, `x ≠ 1` (5.1). ... With `w = 1 - 1/c`, (5.1) becomes `w^h (1 - w)^k = h^h k^k / N^N`, and
`Y = 4^k F(1)/Q(0)^h = 4^k ((1 - c)/c)^h = 4^k w^h`.*

We prove, over any field of characteristic zero, for `k ≥ 1` and even `h ≥ 2` (the paper's `h ∈ {2, 4}`):

* `one_zero_iff`: `t - c` is a solution (for some `H`, `L`) iff `x ≠ 1` and `h^h x^N = (Nx - k)^h`, with `x = kc/N`;
* `one_zero_level`: then `L = F(1) = (1 - c)^h`, and if `c ≠ 0`, `Y = 4^k w^h` with `w = 1 - 1/c`, and
  `w^h (1 - w)^k = h^h k^k / N^N`.
-/

open Polynomial

namespace PaperB

variable {K : Type*} [Field K] [CharZero K]

lemma Fpoly_one (k h : ℕ) (c : K) : Fpoly k h 0 (X - C c) = X ^ k * (X - C c) ^ h := by
  simp [Fpoly]

lemma Dpoly_one (k h : ℕ) (c : K) (hN : ((k + h : ℕ) : K) ≠ 0) :
    Dpoly k h 0 (X - C c) = C ((k + h : ℕ) : K) * (X - C ((k : K) * c / ((k + h : ℕ) : K))) := by
  unfold Dpoly
  simp only [↓reduceIte, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  have e : ((k + h : ℕ) : K) * ((k : K) * c / ((k + h : ℕ) : K)) = k * c := by field_simp
  have e2 : (C ((k + h : ℕ) : K) : K[X]) * C ((k : K) * c / ((k + h : ℕ) : K)) = C ((k : K) * c) := by
    rw [← C_mul, e]
  have e3 : (C ((k + h : ℕ) : K) : K[X]) = C (k : K) + C (h : K) := by rw [Nat.cast_add, C_add]
  have e4 : (C ((k : K) * c) : K[X]) = C (k : K) * C c := C_mul
  linear_combination e2 - X * e3 + e4

/-- `F' = t^{k-1} (t - c)^{h-1} (k (t - c) + h t)`. -/
lemma derivative_Fone (k h : ℕ) (hk : 1 ≤ k) (hh : 1 ≤ h) (c : K) :
    derivative (X ^ k * (X - C c) ^ h) =
      X ^ (k - 1) * (X - C c) ^ (h - 1) * (C (k : K) * (X - C c) + C (h : K) * X) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  simp only [derivative_mul, derivative_X_pow, derivative_pow, derivative_sub, derivative_X, derivative_C,
    sub_zero, mul_one, Nat.add_sub_cancel]
  simp only [map_natCast]
  push_cast
  ring

/-- **Paper B, equation (5.1).** -/
theorem one_zero_iff (k h : ℕ) (hk : 1 ≤ k) (hh : Even h) (hh2 : 2 ≤ h) (c : K) :
    (∃ (H : K[X]) (L : K), SolvesWith k h 0 (X - C c) H L) ↔
      ((k : K) * c / ((k + h : ℕ) : K) ≠ 1 ∧
        (h : K) ^ h * ((k : K) * c / ((k + h : ℕ) : K)) ^ (k + h) =
          (((k + h : ℕ) : K) * ((k : K) * c / ((k + h : ℕ) : K)) - k) ^ h) := by
  set N : K := ((k + h : ℕ) : K) with hNdef
  have hN : N ≠ 0 := by rw [hNdef]; exact_mod_cast (show k + h ≠ 0 by omega)
  have hk0 : (k : K) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hh0 : (h : K) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  set x : K := (k : K) * c / N with hxdef
  have hc : c = N * x / k := by rw [hxdef]; field_simp
  have hNsum : N = k + h := by rw [hNdef]; push_cast; ring
  have hD := Dpoly_one k h c hN
  rw [← hNdef, ← hxdef] at hD
  have hderiv := derivative_Fone k h hk (by omega) c
  -- `k (t - c) + h t = N (t - x)`
  have hlin : C (k : K) * (X - C c) + C (h : K) * X = C N * (X - C x) := by
    rw [hc, hNsum]
    have : (k : K) * ((k + h) * x / k) = k * x + h * x := by field_simp
    rw [mul_sub, ← C_mul, this, C_add, C_add, C_mul, C_mul]
    ring
  rw [hlin] at hderiv
  -- the key identity: `F(1) = F(x)` iff (5.1)
  have hkey : (1 - c) ^ h = x ^ k * (x - c) ^ h ↔ (h : K) ^ h * x ^ (k + h) = (N * x - k) ^ h := by
    have e1 : (k : K) * (1 - c) = -(N * x - k) := by rw [hc]; field_simp; ring
    have e2 : (k : K) * (x - c) = -((h : K) * x) := by rw [hc, hNsum]; field_simp; ring
    have hkh : (k : K) ^ h ≠ 0 := pow_ne_zero h hk0
    constructor
    · intro h1
      have := congrArg (fun y => (k : K) ^ h * y) h1
      rw [← mul_pow, e1, hh.neg_pow, mul_left_comm, ← mul_pow, e2, hh.neg_pow, mul_pow] at this
      rw [this]
      ring
    · intro h1
      apply mul_left_cancel₀ hkh
      rw [← mul_pow, e1, hh.neg_pow, mul_left_comm, ← mul_pow, e2, hh.neg_pow, mul_pow, ← h1]
      ring
  constructor
  · rintro ⟨H, L, heq, h1⟩
    have h1 := h1 rfl
    rw [Fpoly_one, hD] at heq
    have ex := congrArg (fun q => q.eval x) heq
    have e1 := congrArg (fun q => q.eval 1) heq
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_add, sub_self, mul_zero, zero_pow two_ne_zero,
      zero_mul, zero_add, h1, add_zero, one_pow, one_mul] at ex e1
    refine ⟨?_, hkey.mp (by rw [e1, ex])⟩
    -- `x = 1` is impossible
    intro hx1
    rw [hx1] at heq hderiv
    have hH : (X - C 1) * (H /ₘ (X - C 1)) = H := mul_divByMonic_eq_iff_isRoot.mpr h1
    set H₂ := H /ₘ (X - C 1)
    have hd := congrArg derivative heq
    rw [hderiv, ← hH] at hd
    simp only [derivative_add, derivative_C, add_zero, derivative_mul, derivative_pow, derivative_sub,
      derivative_X, sub_zero, mul_one, zero_mul, zero_add] at hd
    -- cancel one factor `t - 1` and evaluate at `1`
    have hX1 : (X - C (1 : K)) ≠ 0 := X_sub_C_ne_zero 1
    have hd' : (X - C 1) * (X ^ (k - 1) * (X - C c) ^ (h - 1) * C N) =
        (X - C 1) * ((X - C 1) * (C N ^ 2 * (C 2 * H₂ + (X - C 1) * derivative H₂ +
          (X - C 1) * derivative H₂ - (X - C 1) * derivative H₂ + H₂))) := by
      simp only [Nat.cast_ofNat] at hd
      linear_combination hd
    have hd'' := mul_left_cancel₀ hX1 hd'
    have hv := congrArg (fun q => q.eval 1) hd''
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_mul, one_pow, one_mul] at hv
    have hc1 : (1 : K) - c ≠ 0 := by
      rw [hc, hx1, mul_one, hNsum]
      intro h0
      have : ((k : K) - (k + h)) / k = 0 := by rw [← h0]; field_simp
      rw [div_eq_zero_iff] at this
      rcases this with h3 | h3
      · exact hh0 (by linear_combination -h3)
      · exact hk0 h3
    exact mul_ne_zero (pow_ne_zero _ hc1) hN hv
  · rintro ⟨hx1, heqn⟩
    have hF1 := hkey.mpr heqn
    set F : K[X] := X ^ k * (X - C c) ^ h with hF
    set p : K[X] := F - C (F.eval x) with hp
    have hpx : p.IsRoot x := by simp [hp]
    have hG : (X - C x) * (p /ₘ (X - C x)) = p := mul_divByMonic_eq_iff_isRoot.mpr hpx
    set G := p /ₘ (X - C x)
    have hGx : G.IsRoot x := by
      have hdp := congrArg derivative hG
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, hp, derivative_sub,
        derivative_C, sub_zero, hF, hderiv] at hdp
      have := congrArg (fun q => q.eval x) hdp
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_mul, zero_add] at this
      show G.eval x = 0
      linear_combination this
    have hG2 : (X - C x) * (G /ₘ (X - C x)) = G := mul_divByMonic_eq_iff_isRoot.mpr hGx
    set G₂ := G /ₘ (X - C x)
    refine ⟨C (1 / N ^ 2) * G₂, F.eval x, ?_, ?_⟩
    · rw [Fpoly_one, hD, ← hF]
      have e : (C N : K[X]) ^ 2 * C (1 / N ^ 2) = 1 := by
        rw [← map_pow, ← map_mul, one_div, mul_inv_cancel₀ (pow_ne_zero 2 hN), map_one]
      have hFG : F = (X - C x) ^ 2 * G₂ + C (F.eval x) := by
        have h5 := hG
        rw [← hG2, hp] at h5
        linear_combination -h5
      conv_lhs => rw [hFG]
      linear_combination (-(X - C x) ^ 2 * G₂) * e
    · intro _
      have hpe : p.eval 1 = 0 := by
        simp only [hp, hF, eval_sub, eval_mul, eval_pow, eval_X, eval_C, one_pow, one_mul]
        rw [hF1]
        ring
      rw [← hG, ← hG2] at hpe
      simp only [eval_mul, eval_sub, eval_X, eval_C] at hpe
      have hx1' : (1 : K) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
      have hG21 : G₂.eval 1 = 0 := by
        rcases mul_eq_zero.mp hpe with h0 | h0
        · exact absurd h0 hx1'
        · rcases mul_eq_zero.mp h0 with h3 | h3
          · exact absurd h3 hx1'
          · exact h3
      simp [hG21]

/-- **The level and the value `Y` at width one.** For a solution `t - c` with its `H`, `L`: `L = (1 - c)^h`; if
moreover `c ≠ 0`, then with `w = 1 - 1/c`: `Y = 4^k w^h` and `w^h (1 - w)^k = h^h k^k / N^N`. -/
theorem one_zero_level (k h : ℕ) (hk : 1 ≤ k) (hh : Even h) (hh2 : 2 ≤ h) (c : K) (H : K[X]) (L : K)
    (hs : SolvesWith k h 0 (X - C c) H L) :
    L = (1 - c) ^ h ∧ (c ≠ 0 → Yval k h (X - C c) L = 4 ^ k * (1 - 1 / c) ^ h ∧
      (1 - 1 / c) ^ h * (1 - (1 - 1 / c)) ^ k = (h : K) ^ h * (k : K) ^ k / ((k + h : ℕ) : K) ^ (k + h)) := by
  have hL : L = (1 - c) ^ h := by
    obtain ⟨heq, h1⟩ := hs
    have := congrArg (fun q => q.eval 1) heq
    simp only [Fpoly_one, eval_mul, eval_pow, eval_X, eval_sub, eval_C, eval_add, h1 rfl, mul_zero, zero_add,
      one_pow, one_mul] at this
    exact this.symm
  refine ⟨hL, fun hc0 => ⟨?_, ?_⟩⟩
  · rw [Yval, hL]
    simp only [eval_sub, eval_X, eval_C, zero_sub]
    have e1 : (1 : K) - 1 / c = -(1 - c) / c := by field_simp; ring
    rw [e1, div_pow, hh.neg_pow, hh.neg_pow]
    ring
  · obtain ⟨_, heqn⟩ := (one_zero_iff k h hk hh hh2 c).mp ⟨H, L, hs⟩
    set N : K := ((k + h : ℕ) : K) with hNdef
    have hN : N ≠ 0 := by rw [hNdef]; exact_mod_cast (show k + h ≠ 0 by omega)
    have hk0 : (k : K) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hNsum : N = k + h := by rw [hNdef]; push_cast; ring
    have e1 : (1 : K) - 1 / c = (c - 1) / c := by field_simp
    have e2 : (1 : K) - (1 - 1 / c) = 1 / c := by ring
    -- from (5.1): `h^h (kc/N)^N = (k(c - 1))^h`
    have h3 : (h : K) ^ h * ((k : K) * c / N) ^ (k + h) = ((k : K) * (c - 1)) ^ h := by
      rw [heqn]
      congr 1
      field_simp
    have key : (c - 1) ^ h * N ^ (k + h) = (h : K) ^ h * (k : K) ^ k * c ^ (k + h) := by
      have h4 : (k : K) ^ h * ((c - 1) ^ h * N ^ (k + h) - (h : K) ^ h * (k : K) ^ k * c ^ (k + h)) = 0 := by
        rw [div_pow, mul_pow, mul_pow] at h3
        field_simp at h3
        linear_combination -h3
      have := (mul_eq_zero.mp h4).resolve_left (pow_ne_zero _ hk0)
      linear_combination this
    rw [e2, e1, div_pow, div_pow, one_pow]
    field_simp
    linear_combination key

end PaperB

#print axioms PaperB.one_zero_iff
#print axioms PaperB.one_zero_level
