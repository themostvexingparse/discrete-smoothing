import PaperB.OneZeroY4

/-!
# Paper B, Theorem 5.1(1) by integrality, whenever `N = k + h` has an odd prime factor

Paper B, Theorem 5.1(1): *the squared values `Y` separate the solutions.* With `w = 1 - 1/c`, `Y = 4^k w^h` and
`w^h (1 - w)^k = h^h k^k / N^N` (`PaperB.one_zero_level`). If two solutions have the same `Y` but `w' ≠ w`, then
`w' = η w` with `η^h = 1` and `1 - w' = ζ (1 - w)` with `ζ^k = 1`, so `w η (1 - θ) = 1 - ζ` and
`(1 - w) η (1 - θ) = η - 1` with `θ = ζ/η ≠ 1`, `θ^M = 1`, `M = h k`. Since `(1 - θ) Σ_{j<M} j θ^j = -M`, the numbers
`M w` and `M (1 - w)` are algebraic integers, hence so is the rational number `M^N h^h k^k / N^N`. So
`N^N ∣ M^N h^h k^k`, which is impossible if a prime `p` divides `N` but not `h` (then `p` divides neither `k` nor
`M`).

* `one_zero_Y_injective_of_prime`: for even `h ≥ 2`, `k ≥ 1` and a prime `p ∣ k + h` with `p ∤ h`, two solutions
  `t - c₁`, `t - c₂` (`e = 0`, `m = 1`) with equal `Y` are equal;
* `one_zero_Y_injective_of_odd_prime`: the case `h ∈ {2, 4}` with an odd prime `p ∣ k + h`. This covers every odd
  `k`, and every even `k` for which `k + h` is not a power of `2`.

Not in this file: `k + h` a power of `2` (for `h = 2`: `k = 2^r - 2`; for `h = 4`: `k = 2^r - 4`).
-/

open Polynomial

namespace PaperB

/-- `(1 - θ) Σ_{j<n} j θ^j = Σ_{j<n} θ^j - 1 - (n - 1) θ^n`. -/
lemma one_sub_mul_sum_mul_pow {R : Type*} [CommRing R] (θ : R) (n : ℕ) :
    (1 - θ) * ∑ j ∈ Finset.range n, (j : R) * θ ^ j = ∑ j ∈ Finset.range n, θ ^ j - 1 - ((n : R) - 1) * θ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    push_cast
    ring

/-- For `θ^M = 1`, `θ ≠ 1`: `(1 - θ) Σ_{j<M} j θ^j = -M`. -/
lemma one_sub_mul_sum_eq {θ : ℂ} {M : ℕ} (hθ : θ ^ M = 1) (hθ1 : θ ≠ 1) :
    (1 - θ) * ∑ j ∈ Finset.range M, (j : ℂ) * θ ^ j = -(M : ℂ) := by
  rw [one_sub_mul_sum_mul_pow, hθ]
  have hg := geom_sum_mul θ M
  rw [hθ, sub_self] at hg
  have h0 : ∑ i ∈ Finset.range M, θ ^ i = 0 :=
    (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hθ1)
  rw [h0]
  ring

/-- `(h k)^N h^h k^k / N^N` is not an algebraic integer if a prime divides `N = k + h` but not `h`. -/
lemma not_isIntegral_of_prime {k h p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hpN : p ∣ k + h) (hph : ¬ p ∣ h) :
    ¬ IsIntegral ℤ (((h * k : ℕ) : ℂ) ^ (k + h) * ((h : ℂ) ^ h * (k : ℂ) ^ k / ((k + h : ℕ) : ℂ) ^ (k + h))) := by
  intro hint
  have hq : (((h * k : ℕ) : ℂ) ^ (k + h) * ((h : ℂ) ^ h * (k : ℂ) ^ k / ((k + h : ℕ) : ℂ) ^ (k + h))) =
      algebraMap ℚ ℂ (((h * k : ℕ) : ℚ) ^ (k + h) * ((h : ℚ) ^ h * (k : ℚ) ^ k / ((k + h : ℕ) : ℚ) ^ (k + h))) := by
    simp
  rw [hq, isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff] at hint
  obtain ⟨m, hm⟩ := hint
  have hN : ((k + h : ℕ) : ℚ) ^ (k + h) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show k + h ≠ 0 by omega))
  rw [mul_div_assoc', eq_div_iff hN] at hm
  have hmZ : m * ((k + h : ℕ) : ℤ) ^ (k + h) = ((h * k : ℕ) : ℤ) ^ (k + h) * ((h : ℤ) ^ h * (k : ℤ) ^ k) := by
    have : ((m * ((k + h : ℕ) : ℤ) ^ (k + h) : ℤ) : ℚ) =
        ((((h * k : ℕ) : ℤ) ^ (k + h) * ((h : ℤ) ^ h * (k : ℤ) ^ k) : ℤ) : ℚ) := by
      push_cast
      simpa using hm
    exact_mod_cast this
  have hdvdZ : (((k + h) ^ (k + h) : ℕ) : ℤ) ∣ (((h * k) ^ (k + h) * (h ^ h * k ^ k) : ℕ) : ℤ) := ⟨m, by
    have := hmZ; push_cast at this ⊢; linear_combination -this⟩
  have hdvd : (k + h) ^ (k + h) ∣ (h * k) ^ (k + h) * (h ^ h * k ^ k) := Int.natCast_dvd_natCast.mp hdvdZ
  have hpk : ¬ p ∣ k := fun h' => hph ((Nat.dvd_add_right h').mp hpN)
  have hp1 : p ∣ (h * k) ^ (k + h) * (h ^ h * k ^ k) := (dvd_pow hpN (by omega)).trans hdvd
  rcases hp.dvd_mul.mp hp1 with h1 | h1
  · rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow h1) with h2 | h2
    · exact hph h2
    · exact hpk h2
  · rcases hp.dvd_mul.mp h1 with h2 | h2
    · exact hph (hp.dvd_of_dvd_pow h2)
    · exact hpk (hp.dvd_of_dvd_pow h2)

/-- A solution `t - c` (even `h ≥ 2`) has `c ≠ 0`. -/
lemma ne_zero_of_solution_gen {k h : ℕ} (hk : 1 ≤ k) (hh : Even h) (hh2 : 2 ≤ h) {c : ℂ} {H : ℂ[X]} {L : ℂ}
    (hs : SolvesWith k h 0 (X - C c) H L) : c ≠ 0 := by
  rintro rfl
  obtain ⟨-, heqn⟩ := (one_zero_iff k h hk hh hh2 (0 : ℂ)).mp ⟨H, L, hs⟩
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [mul_zero, zero_div, zero_pow (by omega), mul_zero, mul_zero, zero_sub] at heqn
  exact hk0 (neg_eq_zero.mp ((pow_eq_zero_iff (by omega)).mp heqn.symm))

lemma mem_of_pow_eq_one {x : ℂ} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) : x ∈ integralClosure ℤ ℂ := by
  rw [mem_integralClosure_iff]
  exact IsIntegral.of_pow hn (by rw [hx]; exact isIntegral_one)

/-- **Paper B, Theorem 5.1(1)** for even `h ≥ 2`, whenever a prime divides `k + h` but not `h`. -/
theorem one_zero_Y_injective_of_prime {k h p : ℕ} (hk : 1 ≤ k) (hh : Even h) (hh2 : 2 ≤ h) (hp : p.Prime)
    (hpN : p ∣ k + h) (hph : ¬ p ∣ h) {c₁ c₂ : ℂ} {H₁ H₂ : ℂ[X]} {L₁ L₂ : ℂ}
    (hs₁ : SolvesWith k h 0 (X - C c₁) H₁ L₁) (hs₂ : SolvesWith k h 0 (X - C c₂) H₂ L₂)
    (hY : Yval k h (X - C c₁) L₁ = Yval k h (X - C c₂) L₂) : c₁ = c₂ := by
  have hc₁ := ne_zero_of_solution_gen hk hh hh2 hs₁
  have hc₂ := ne_zero_of_solution_gen hk hh hh2 hs₂
  obtain ⟨hY₁, hA₁⟩ := (one_zero_level k h hk hh hh2 c₁ H₁ L₁ hs₁).2 hc₁
  obtain ⟨hY₂, hA₂⟩ := (one_zero_level k h hk hh hh2 c₂ H₂ L₂ hs₂).2 hc₂
  set w₁ := 1 - 1 / c₁ with hw₁
  set w₂ := 1 - 1 / c₂ with hw₂
  set A : ℂ := (h : ℂ) ^ h * (k : ℂ) ^ k / ((k + h : ℕ) : ℂ) ^ (k + h) with hA
  have hpow : w₂ ^ h = w₁ ^ h := by
    rw [hY₁, hY₂] at hY
    exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hY).symm
  have hA0 : A ≠ 0 := by
    rw [hA]
    have : ((k + h : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k + h ≠ 0 by omega)
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hh0) (pow_ne_zero _ hk0)) (pow_ne_zero _ this)
  have hw0 : w₁ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega), zero_mul] at hA₁
    exact hA0 hA₁.symm
  have hw1 : 1 - w₁ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega), mul_zero] at hA₁
    exact hA0 hA₁.symm
  by_contra hne
  have hwne : w₂ ≠ w₁ := by
    intro he
    apply hne
    have : 1 / c₁ = 1 / c₂ := by linear_combination he
    simpa using this
  set η := w₂ / w₁ with hηdef
  have hη : w₂ = η * w₁ := by rw [hηdef]; field_simp
  have hηh : η ^ h = 1 := by rw [hηdef, div_pow, hpow, div_self (pow_ne_zero _ hw0)]
  have hη0 : η ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hηh
    exact zero_ne_one hηh
  have hk' : (1 - w₂) ^ k = (1 - w₁) ^ k := by
    have e : w₂ ^ h * (1 - w₂) ^ k = w₁ ^ h * (1 - w₁) ^ k := by rw [hA₁, hA₂]
    rw [hpow] at e
    exact mul_left_cancel₀ (pow_ne_zero _ hw0) e
  set ζ := (1 - w₂) / (1 - w₁) with hζdef
  have hζ : 1 - w₂ = ζ * (1 - w₁) := by rw [hζdef]; field_simp
  have hζk : ζ ^ k = 1 := by rw [hζdef, div_pow, hk', div_self (pow_ne_zero _ hw1)]
  set θ := ζ / η with hθdef
  have hθ1 : θ ≠ 1 := by
    intro h1
    rw [hθdef, div_eq_one_iff_eq hη0] at h1
    rw [hη, h1] at hζ
    have hη1 : η = 1 := by linear_combination -hζ
    exact hwne (by rw [hη, hη1, one_mul])
  set M : ℕ := h * k with hMdef
  have hM0 : 0 < M := Nat.mul_pos (by omega) (by omega)
  have hθM : θ ^ M = 1 := by
    rw [hθdef, div_pow, hMdef, pow_mul', hζk, one_pow, mul_comm, pow_mul', hηh, one_pow, div_one]
  set s := ∑ j ∈ Finset.range M, (j : ℂ) * θ ^ j with hsdef
  have hs : (1 - θ) * s = -(M : ℂ) := one_sub_mul_sum_eq hθM hθ1
  have e1 : w₁ * (η - ζ) = 1 - ζ := by linear_combination -hζ - hη
  have e2 : η * (1 - θ) = η - ζ := by rw [hθdef]; field_simp
  have e1' : w₁ * η * (1 - θ) = 1 - ζ := by rw [mul_assoc, e2]; exact e1
  have e1'' : (1 - w₁) * η * (1 - θ) = η - 1 := by rw [mul_assoc, e2]; linear_combination -e1
  have hηinv : η * η ^ (h - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel (by omega), hηh]
  have hMw : (M : ℂ) * w₁ = -s * (1 - ζ) * η ^ (h - 1) := by
    linear_combination w₁ * hs - s * η ^ (h - 1) * e1' + s * w₁ * (1 - θ) * hηinv
  have hMw' : (M : ℂ) * (1 - w₁) = -s * (η - 1) * η ^ (h - 1) := by
    linear_combination (1 - w₁) * hs - s * η ^ (h - 1) * e1'' + s * (1 - w₁) * (1 - θ) * hηinv
  -- integrality
  have hηi := mem_of_pow_eq_one (by omega) hηh
  have hζi := mem_of_pow_eq_one (by omega) hζk
  have hθi := mem_of_pow_eq_one hM0 hθM
  have hsi : s ∈ integralClosure ℤ ℂ :=
    Subalgebra.sum_mem _ (fun j _ => Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ j) (Subalgebra.pow_mem _ hθi _))
  have hMwi : (M : ℂ) * w₁ ∈ integralClosure ℤ ℂ := by
    rw [hMw]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.neg_mem _ hsi)
      (Subalgebra.sub_mem _ (Subalgebra.one_mem _) hζi)) (Subalgebra.pow_mem _ hηi _)
  have hMwi' : (M : ℂ) * (1 - w₁) ∈ integralClosure ℤ ℂ := by
    rw [hMw']
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.neg_mem _ hsi)
      (Subalgebra.sub_mem _ hηi (Subalgebra.one_mem _))) (Subalgebra.pow_mem _ hηi _)
  have hAi : (M : ℂ) ^ (k + h) * A ∈ integralClosure ℤ ℂ := by
    have e : (M : ℂ) ^ (k + h) * A = ((M : ℂ) * w₁) ^ h * ((M : ℂ) * (1 - w₁)) ^ k := by
      rw [← hA₁, mul_pow, mul_pow, pow_add]; ring
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hMwi _) (Subalgebra.pow_mem _ hMwi' _)
  apply not_isIntegral_of_prime hk hp hpN hph
  rw [mem_integralClosure_iff, hA, hMdef] at hAi
  exact hAi

/-- **Paper B, Theorem 5.1(1)** for `h ∈ {2, 4}` whenever `k + h` has an odd prime factor (every odd `k`, and every
even `k` with `k + h` not a power of `2`). -/
theorem one_zero_Y_injective_of_odd_prime {k h p : ℕ} (hk : 1 ≤ k) (hh : h = 2 ∨ h = 4) (hp : p.Prime)
    (hpo : Odd p) (hpN : p ∣ k + h) {c₁ c₂ : ℂ} {H₁ H₂ : ℂ[X]} {L₁ L₂ : ℂ}
    (hs₁ : SolvesWith k h 0 (X - C c₁) H₁ L₁) (hs₂ : SolvesWith k h 0 (X - C c₂) H₂ L₂)
    (hY : Yval k h (X - C c₁) L₁ = Yval k h (X - C c₂) L₂) : c₁ = c₂ := by
  have hp2 : ¬ p ∣ 2 := fun h2 => by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst this
    exact (Nat.not_even_iff_odd.mpr hpo) even_two
  have hph : ¬ p ∣ h := by
    rcases hh with rfl | rfl
    · exact hp2
    · exact fun h4 => hp2 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact h4))
  have hhe : Even h := by rcases hh with rfl | rfl <;> decide
  have hh2 : 2 ≤ h := by omega
  exact one_zero_Y_injective_of_prime hk hhe hh2 hp hpN hph hs₁ hs₂ hY

end PaperB

#print axioms PaperB.one_zero_Y_injective_of_prime
#print axioms PaperB.one_zero_Y_injective_of_odd_prime
