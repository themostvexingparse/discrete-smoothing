import PaperB.OneZeroY

/-!
# Paper B, Theorem 5.1(1) for `h = 4` at odd `k`: distinct solutions have distinct `Y`

Paper B, Theorem 5.1(1): *distinct solutions have distinct `Y`.* With `w = 1 - 1/c`, `Y = 4^k w^4` and
`w^4 (1 - w)^k = 4^4 k^k / N^N`, `N = k + 4` (`PaperB.one_zero_level`). Equal `Y` gives `w' = ε w` with `ε^4 = 1`. If
`ε ≠ 1`, then `ζ = (1 - ε w)/(1 - w)` has `ζ^k = 1`, `ζ ≠ 1`, and `w = (ζ - 1)/(ζ - ε)`. The number `ζ - ε` is a unit
among the algebraic integers: for `ε = -1` its inverse is `Σ_{i < (k+1)/2} ζ^{2i}`, and for `ε² = -1` the product
`(ζ - ε)(ζ + ε) = 1 + ζ²` has the inverse `Σ_{i < (k+1)/2} ζ^{4i}`. So `w` is an algebraic integer, hence so is
`w^4 (1 - w)^k = 4^4 k^k / N^N`; but this rational number is not an integer, because `N` is odd, prime to `k`, and
`N ≥ 5`.

(The paper proves (1) for `h ∈ {2, 4}` and all `k` by valuations; here `h = 4` with odd `k`, by the integrality
argument above, as `OneZeroY.lean` does for `h = 2`.)

* `one_zero_four_Y_injective`: two solutions `t - c₁`, `t - c₂` of the system with `h = 4`, `e = 0`, `m = 1`, odd `k`,
  with equal `Y`, are equal.

Not in this file: even `k`.
-/

open Polynomial

namespace PaperB

/-- `256 k^k / (k + 4)^{k+4}` is not an algebraic integer for odd `k`. -/
lemma not_isIntegral_const4 {k : ℕ} (hk : Odd k) :
    ¬ IsIntegral ℤ ((256 : ℂ) * (k : ℂ) ^ k / ((k + 4 : ℕ) : ℂ) ^ (k + 4)) := by
  intro hint
  have hq : ((256 : ℂ) * (k : ℂ) ^ k / ((k + 4 : ℕ) : ℂ) ^ (k + 4)) =
      algebraMap ℚ ℂ ((256 : ℚ) * (k : ℚ) ^ k / ((k + 4 : ℕ) : ℚ) ^ (k + 4)) := by
    simp
  rw [hq, isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff] at hint
  obtain ⟨m, hm⟩ := hint
  have hN : ((k + 4 : ℕ) : ℚ) ^ (k + 4) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show k + 4 ≠ 0 by omega))
  rw [eq_div_iff hN] at hm
  have hmZ : m * ((k + 4 : ℕ) : ℤ) ^ (k + 4) = 256 * (k : ℤ) ^ k := by
    have : ((m * ((k + 4 : ℕ) : ℤ) ^ (k + 4) : ℤ) : ℚ) = ((256 * (k : ℤ) ^ k : ℤ) : ℚ) := by
      push_cast
      simpa using hm
    exact_mod_cast this
  have hdvdZ : (((k + 4) ^ (k + 4) : ℕ) : ℤ) ∣ ((256 * k ^ k : ℕ) : ℤ) := ⟨m, by
    have := hmZ; push_cast at this ⊢; linear_combination -this⟩
  have hdvd : (k + 4) ^ (k + 4) ∣ 256 * k ^ k := Int.natCast_dvd_natCast.mp hdvdZ
  have hodd : Odd (k + 4) := by obtain ⟨q, hq⟩ := hk; exact ⟨q + 2, by omega⟩
  have hcop : Nat.Coprime ((k + 4) ^ (k + 4)) (256 * k ^ k) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · rw [show (256 : ℕ) = 2 ^ 8 by norm_num]
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.coprime_two_left]
      exact hodd
    · apply Nat.Coprime.pow_right
      rw [add_comm, Nat.coprime_add_self_left, show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hk)
  have hg := Nat.gcd_eq_left hdvd
  rw [Nat.Coprime] at hcop
  rw [hcop] at hg
  have : 5 ^ (k + 4) ≤ (k + 4) ^ (k + 4) := Nat.pow_le_pow_left (by obtain ⟨q, hq⟩ := hk; omega) _
  have : 1 < 5 ^ (k + 4) := Nat.one_lt_pow (by omega) (by norm_num)
  omega

/-- A solution `t - c` (`h = 4`) has `c ≠ 0`. -/
lemma ne_zero_of_solution4 {k : ℕ} (hk : 1 ≤ k) {c : ℂ} {H : ℂ[X]} {L : ℂ} (hs : SolvesWith k 4 0 (X - C c) H L) :
    c ≠ 0 := by
  rintro rfl
  obtain ⟨-, heqn⟩ := (one_zero_iff k 4 hk (by decide) (by norm_num) (0 : ℂ)).mp ⟨H, L, hs⟩
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp at heqn
  have h := heqn.symm
  rw [Even.neg_pow (by decide)] at h
  exact hk0 (pow_eq_zero_iff (n := 4) (by norm_num) |>.mp h)

lemma int_two : (2 : ℂ) ∈ integralClosure ℤ ℂ := by
  rw [show (2 : ℂ) = 1 + 1 by norm_num]
  exact Subalgebra.add_mem _ (Subalgebra.one_mem _) (Subalgebra.one_mem _)

/-- The key step: if `w ≠ 0`, `1 - w ≠ 0`, `ε^4 = 1`, `ε ≠ 1` and `(1 - ε w)^k = (1 - w)^k` for odd `k`, then `w` is
an algebraic integer. -/
lemma isIntegral_w {k : ℕ} (hk : Odd k) {w ε : ℂ} (hw0 : w ≠ 0) (hw1 : 1 - w ≠ 0) (hε4 : ε ^ 4 = 1)
    (hε : ε = -1 ∨ ε ^ 2 = -1) (he : (1 - ε * w) ^ k = (1 - w) ^ k) : w ∈ integralClosure ℤ ℂ := by
  set ζ := (1 - ε * w) / (1 - w) with hζdef
  have hζk : ζ ^ k = 1 := by rw [hζdef, div_pow, he, div_self (pow_ne_zero _ hw1)]
  have hε1 : ε ≠ 1 := by
    rintro rfl
    rcases hε with h | h <;> norm_num at h
  have hζ1 : ζ ≠ 1 := by
    intro h1
    rw [hζdef, div_eq_one_iff_eq hw1] at h1
    have : (ε - 1) * w = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp this with h | h
    · exact hε1 (by linear_combination h)
    · exact hw0 h
  have hw : w * (ζ - ε) = ζ - 1 := by
    rw [hζdef]; field_simp; ring
  have hint : ∀ x : ℂ, x ^ 4 = 1 → x ∈ integralClosure ℤ ℂ := fun x hx => by
    rw [mem_integralClosure_iff]
    exact IsIntegral.of_pow (by norm_num : 0 < 4) (by rw [hx]; exact isIntegral_one)
  have hζint : ζ ∈ integralClosure ℤ ℂ := by
    rw [mem_integralClosure_iff]
    exact IsIntegral.of_pow hk.pos (by rw [hζk]; exact isIntegral_one)
  have hεint := hint ε hε4
  -- an integral inverse `v` of `ζ - ε`
  obtain ⟨v, hvint, hv⟩ : ∃ v ∈ integralClosure ℤ ℂ, (ζ - ε) * v = 1 := by
    rcases hε with h | h
    · refine ⟨∑ i ∈ Finset.range ((k + 1) / 2), ζ ^ (2 * i),
        Subalgebra.sum_mem _ (fun i _ => Subalgebra.pow_mem _ hζint _), ?_⟩
      rw [h, sub_neg_eq_add, add_comm]
      exact one_add_mul_sum_even hk hζk hζ1
    · have hζ2k : (ζ ^ 2) ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζk, one_pow]
      have hζ21 : ζ ^ 2 ≠ 1 := by
        intro h2
        obtain ⟨q, hq⟩ := hk
        apply hζ1
        have : ζ ^ k = ζ * (ζ ^ 2) ^ q := by rw [hq, ← pow_mul, pow_succ', mul_comm 2 q]
        rw [h2, one_pow, mul_one] at this
        rw [← this, hζk]
      have hS := one_add_mul_sum_even hk hζ2k hζ21
      refine ⟨(ζ + ε) * ∑ i ∈ Finset.range ((k + 1) / 2), (ζ ^ 2) ^ (2 * i),
        Subalgebra.mul_mem _ (Subalgebra.add_mem _ hζint hεint)
          (Subalgebra.sum_mem _ (fun i _ => Subalgebra.pow_mem _ (Subalgebra.pow_mem _ hζint _) _)), ?_⟩
      rw [← mul_assoc, show (ζ - ε) * (ζ + ε) = 1 + ζ ^ 2 by linear_combination -h]
      exact hS
  have : w = (ζ - 1) * v := by
    calc w = w * ((ζ - ε) * v) := by rw [hv, mul_one]
      _ = (ζ - 1) * v := by rw [← mul_assoc, hw]
  rw [this]
  exact Subalgebra.mul_mem _ (Subalgebra.sub_mem _ hζint (Subalgebra.one_mem _)) hvint

/-- **Paper B, Theorem 5.1(1) for `h = 4`, odd `k`.** Distinct solutions have distinct `Y`. -/
theorem one_zero_four_Y_injective {k : ℕ} (hk : Odd k) {c₁ c₂ : ℂ} {H₁ H₂ : ℂ[X]} {L₁ L₂ : ℂ}
    (hs₁ : SolvesWith k 4 0 (X - C c₁) H₁ L₁) (hs₂ : SolvesWith k 4 0 (X - C c₂) H₂ L₂)
    (hY : Yval k 4 (X - C c₁) L₁ = Yval k 4 (X - C c₂) L₂) : c₁ = c₂ := by
  have hk1 : 1 ≤ k := hk.pos
  have hc₁ := ne_zero_of_solution4 hk1 hs₁
  have hc₂ := ne_zero_of_solution4 hk1 hs₂
  obtain ⟨hY₁, hA₁⟩ := (one_zero_level k 4 hk1 (by decide) (by norm_num) c₁ H₁ L₁ hs₁).2 hc₁
  obtain ⟨hY₂, hA₂⟩ := (one_zero_level k 4 hk1 (by decide) (by norm_num) c₂ H₂ L₂ hs₂).2 hc₂
  set w₁ := 1 - 1 / c₁ with hw₁
  set w₂ := 1 - 1 / c₂ with hw₂
  set A : ℂ := ((4 : ℕ) : ℂ) ^ 4 * (k : ℂ) ^ k / ((k + 4 : ℕ) : ℂ) ^ (k + 4) with hA
  have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4 : (w₂ ^ 2) ^ 2 = (w₁ ^ 2) ^ 2 := by
    rw [hY₁, hY₂] at hY
    rw [← pow_mul, ← pow_mul]
    exact (mul_left_cancel₀ h4k hY).symm
  have hA0 : A ≠ 0 := by
    rw [hA]
    have : ((k + 4 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k + 4 ≠ 0 by omega)
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hk0)) (pow_ne_zero _ this)
  have hw0 : w₁ ≠ 0 := by
    rintro h0
    rw [h0] at hA₁
    simp at hA₁
    exact hA0 (by rw [hA]; exact hA₁.symm)
  have hw1 : 1 - w₁ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega), mul_zero] at hA₁
    exact hA0 hA₁.symm
  -- `w₂ = ε w₁` with `ε = 1`, `ε = -1` or `ε² = -1`
  set ε := w₂ / w₁ with hεdef
  have hεw : w₂ = ε * w₁ := by rw [hεdef]; field_simp
  have hε4 : ε ^ 4 = 1 := by
    rw [hεdef, div_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, h4, div_self]
    exact pow_ne_zero _ (pow_ne_zero _ hw0)
  have hcases : ε = 1 ∨ ε = -1 ∨ ε ^ 2 = -1 := by
    have : (ε ^ 2) ^ 2 = 1 ^ 2 := by rw [← pow_mul, one_pow]; exact hε4
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [one_pow]; exact h : ε ^ 2 = 1 ^ 2) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h)
  rcases hcases with h1 | hε
  · rw [h1, one_mul] at hεw
    have : 1 / c₁ = 1 / c₂ := by linear_combination hεw
    simpa using this
  · exfalso
    have he : (1 - ε * w₁) ^ k = (1 - w₁) ^ k := by
      have e : (ε * w₁) ^ 4 * (1 - ε * w₁) ^ k = w₁ ^ 4 * (1 - w₁) ^ k := by
        rw [← hεw, hA₂, hA₁]
      rw [mul_pow, hε4, one_mul] at e
      exact mul_left_cancel₀ (pow_ne_zero 4 hw0) e
    have hwint := isIntegral_w hk hw0 hw1 hε4 hε he
    have hAint : A ∈ integralClosure ℤ ℂ := by
      have e : A = w₁ ^ 4 * (1 - w₁) ^ k := hA₁.symm
      rw [e]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hwint _)
        (Subalgebra.pow_mem _ (Subalgebra.sub_mem _ (Subalgebra.one_mem _) hwint) _)
    apply not_isIntegral_const4 hk
    rw [mem_integralClosure_iff, hA] at hAint
    convert hAint using 2
    norm_num

end PaperB

#print axioms PaperB.one_zero_four_Y_injective
