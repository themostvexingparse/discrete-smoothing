import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic

/-!
# The formal flow along the branch (Paper A, Section 5, all coefficients)

We work in `A = K⟦X⟧⟦ε⟧`. `dX` is the derivative in `X`, applied to each coefficient, and `d⁄dX` on `A` is the derivative in `ε`.
Theorem `flow`: if `V̇ = 2 X V' P - 2 k V P - 4 X V P'` and `Ġ = D P + e G` with `D = k G + 2 X G'` and `e` constant in `X`, and if
`N = 2 D' V + D V' + ρ X^{k-1} G` vanishes for `ε = 0`, then `N = 0`.
-/

open PowerSeries

namespace DiscreteSmoothing.Limit.Flow

variable {K : Type*} [Field K] [CharZero K]

/-- The derivative in the inner variable. -/
noncomputable def dX (f : K⟦X⟧⟦X⟧) : K⟦X⟧⟦X⟧ := mk fun r => d⁄dX (coeff r f)

@[simp] lemma coeff_dX (f : K⟦X⟧⟦X⟧) (r : ℕ) : coeff r (dX f) = d⁄dX (coeff r f) := by simp [dX]

lemma dX_add (f g : K⟦X⟧⟦X⟧) : dX (f + g) = dX f + dX g := by ext1 r; simp

lemma dX_mul (f g : K⟦X⟧⟦X⟧) : dX (f * g) = f * dX g + g * dX f := by
  ext1 r
  rw [coeff_dX, coeff_mul, map_sum, map_add, coeff_mul, mul_comm g, coeff_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Derivation.leibniz, coeff_dX, coeff_dX, smul_eq_mul, smul_eq_mul]; ring

lemma dX_C (c : K⟦X⟧) : dX (C c) = C (d⁄dX c) := by
  ext1 r; rw [coeff_dX, coeff_C, coeff_C]; split_ifs <;> simp

lemma dmul_gen {R : Type*} [CommRing R] (f g : R⟦X⟧) : d⁄dX (f * g) = f * d⁄dX g + g * d⁄dX f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma dE_mul (f g : K⟦X⟧⟦X⟧) : d⁄dX (f * g) = f * d⁄dX g + g * d⁄dX f := dmul_gen f g

lemma dX_dE (f : K⟦X⟧⟦X⟧) : dX (d⁄dX f) = d⁄dX (dX f) := by
  ext1 r
  rw [coeff_dX, coeff_derivative, coeff_derivative, coeff_dX, Derivation.leibniz]
  have : d⁄dX ((r : K⟦X⟧) + 1) = 0 := by
    have : ((r : K⟦X⟧) + 1) = C ((r : K) + 1) := by simp
    rw [this, derivative_C]
  rw [this]; simp [mul_comm]

lemma dX_const (c : K) : dX (C (C c) : K⟦X⟧⟦X⟧) = 0 := by rw [dX_C, derivative_C, map_zero]

lemma dE_const (c : K⟦X⟧) : d⁄dX (C c : K⟦X⟧⟦X⟧) = 0 := derivative_C

lemma dX_xpow (q : ℕ) : dX (C (X ^ (q + 1)) : K⟦X⟧⟦X⟧) = C (C ((q : K) + 1)) * C (X ^ q) := by
  rw [dX_C, ← map_mul, Derivation.leibniz_pow, derivative_X, Nat.add_sub_cancel]
  congr 1
  simp only [smul_eq_mul, mul_one, nsmul_eq_mul]
  rw [Nat.cast_succ, map_add, map_one, map_natCast]

lemma two_eq : (2 : K⟦X⟧⟦X⟧) = C (C 2) := by rw [map_ofNat, map_ofNat]

theorem flow {q : ℕ} {ρ : K} {V G D P e : K⟦X⟧⟦X⟧} (hD : D = C (C ((q : K) + 1)) * G + 2 * C X * dX G)
    (hV : d⁄dX V = 2 * C X * dX V * P - 2 * C (C ((q : K) + 1)) * V * P - 4 * C X * V * dX P)
    (hG : d⁄dX G = D * P + e * G) (he : dX e = 0) (hD0 : D ≠ 0)
    (hN : coeff 0 (2 * dX D * V + D * dX V + C (C ρ) * C (X ^ q) * G) = 0) :
    2 * dX D * V + D * dX V + C (C ρ) * C (X ^ q) * G = 0 := by
  have h2X : dX (2 : K⟦X⟧⟦X⟧) = 0 := by rw [two_eq, dX_const]
  have h2E : d⁄dX (2 : K⟦X⟧⟦X⟧) = 0 := by rw [two_eq, dE_const]
  have hxX : dX (C X : K⟦X⟧⟦X⟧) = 1 := by rw [dX_C, derivative_X, map_one]
  have hxs : (C (X ^ (q + 1)) : K⟦X⟧⟦X⟧) = C X * C (X ^ q) := by rw [← map_mul, pow_succ']
  set N := 2 * dX D * V + D * dX V + C (C ρ) * C (X ^ q) * G with hNdef
  set F := D * D * V + C (C ρ) * C (X ^ (q + 1)) * (G * G) with hF
  have hFX : dX F = D * N := by
    rw [hF, hNdef]
    simp only [dX_add, dX_mul, dX_const, dX_xpow]
    rw [hxs]
    generalize dX D = D'
    generalize dX V = V'
    rw [hD]; ring
  have hDE : d⁄dX D = C (C ((q : K) + 1)) * (D * P) + 2 * C X * (dX D * P + D * dX P) + e * D := by
    conv_lhs => rw [hD]
    rw [map_add, dE_mul, dE_mul, dE_mul, dE_const, dE_const, h2E, ← dX_dE, hG, dX_add, dX_mul, dX_mul, he]
    generalize dX D = D'
    have hD' := hD
    generalize dX G = G' at hD' ⊢
    linear_combination (-e) * hD'
  have hFE : d⁄dX F = 2 * C X * P * dX F + 2 * e * F := by
    rw [hFX, hF, hNdef]
    simp only [map_add, dE_mul, dE_const]
    rw [hDE, hV, hG, hxs]; ring
  have h0 : ∀ r, coeff r (dX F) = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      rcases r with _ | r
      · rw [hFX, coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
          hN, mul_zero]
      · -- apply `dX` to the transport equation
        have h1 : d⁄dX (dX F) = dX (2 * C X * P) * dX F + 2 * C X * P * dX (dX F) + 2 * e * dX F := by
          rw [← dX_dE, hFE, dX_add, dX_mul (2 * C X * P), dX_mul (2 * e), dX_mul 2 e, he, h2X]; ring
        have h2 := congrArg (coeff r) h1
        rw [coeff_derivative, map_add, map_add, coeff_mul, coeff_mul, coeff_mul] at h2
        have hz : ∀ p ∈ Finset.antidiagonal r, coeff p.2 (dX F) = 0 := fun p hp =>
          ih _ (by have := Finset.mem_antidiagonal.mp hp; omega)
        rw [Finset.sum_eq_zero fun p hp => by rw [hz p hp, mul_zero],
          Finset.sum_eq_zero fun p hp => by rw [coeff_dX, hz p hp, map_zero, mul_zero],
          Finset.sum_eq_zero fun p hp => by rw [hz p hp, mul_zero], add_zero, add_zero] at h2
        have h3 : ((r : K⟦X⟧) + 1) ≠ 0 := by
          have : ((r : K⟦X⟧) + 1) = C ((r : K) + 1) := by simp
          rw [this, Ne, map_eq_zero_iff _ (C_injective)]
          exact Nat.cast_add_one_ne_zero r
        exact (mul_eq_zero.mp h2).resolve_right h3
  have h1 : D * N = 0 := by rw [← hFX]; ext1 r; rw [h0, map_zero]
  exact (mul_eq_zero.mp h1).resolve_left hD0

/-- Solving a recursion in which the step `r → r + 1` uses the values up to `r`. -/
lemma exists_rec {M : Type*} (a : M) (Φ : ℕ → (ℕ → M) → M) (hΦ : ∀ r f g, (∀ i ≤ r, f i = g i) → Φ r f = Φ r g) :
    ∃ f : ℕ → M, f 0 = a ∧ ∀ r, f (r + 1) = Φ r f := by
  let F : ℕ → ℕ → M := fun r => Nat.rec (fun _ => a) (fun r f => Function.update f (r + 1) (Φ r f)) r
  have hF : ∀ r, F (r + 1) = Function.update (F r) (r + 1) (Φ r (F r)) := fun r => rfl
  have h1 : ∀ r i, i ≤ r → F r i = F i i := by
    intro r
    induction r with
    | zero => intro i hi; rw [Nat.le_zero.mp hi]
    | succ r ih =>
      intro i hi
      rcases Nat.lt_or_ge i (r + 1) with h | h
      · rw [hF, Function.update_of_ne (by omega), ih i (by omega)]
      · rw [show i = r + 1 by omega]
  refine ⟨fun r => F r r, rfl, fun r => ?_⟩
  change F (r + 1) (r + 1) = _
  rw [hF, Function.update_self]
  exact hΦ r _ _ fun i hi => h1 r i hi

/-- Solutions of the two flow equations with given initial values. -/
theorem exists_flow (k : K) (V0 G0 : K⟦X⟧) (P e : K⟦X⟧⟦X⟧) : ∃ V G : K⟦X⟧⟦X⟧, coeff 0 V = V0 ∧ coeff 0 G = G0 ∧
    d⁄dX V = 2 * C X * dX V * P - 2 * C (C k) * V * P - 4 * C X * V * dX P ∧
    d⁄dX G = (C (C k) * G + 2 * C X * dX G) * P + e * G := by
  obtain ⟨v, hv0, hv⟩ := exists_rec V0 (fun r v => C (((r : K) + 1)⁻¹) *
    ∑ p ∈ Finset.antidiagonal r, (2 * X * d⁄dX (v p.1) * coeff p.2 P - 2 * C k * v p.1 * coeff p.2 P - 4 * X * v p.1 * d⁄dX (coeff p.2 P)))
    fun r f g h => by
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [h p.1 (by have := Finset.mem_antidiagonal.mp hp; omega)]
  obtain ⟨g, hg0, hg⟩ := exists_rec G0 (fun r g => C (((r : K) + 1)⁻¹) *
    ∑ p ∈ Finset.antidiagonal r, ((C k * g p.1 + 2 * X * d⁄dX (g p.1)) * coeff p.2 P + g p.1 * coeff p.2 e))
    fun r f g h => by
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [h p.1 (by have := Finset.mem_antidiagonal.mp hp; omega)]
  have hinv : ∀ (r : ℕ) (f : K⟦X⟧), C (((r : K) + 1)⁻¹) * f * ((r : K⟦X⟧) + 1) = f := by
    intro r f
    have h1 : ((r : K⟦X⟧) + 1) = C ((r : K) + 1) := by simp
    rw [h1, mul_right_comm, ← map_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero r), map_one, one_mul]
  have c2 : (2 : K⟦X⟧⟦X⟧) = C 2 := (map_ofNat C 2).symm
  have c4 : (4 : K⟦X⟧⟦X⟧) = C 4 := (map_ofNat C 4).symm
  refine ⟨mk v, mk g, by simp [hv0], by simp [hg0], ?_, ?_⟩
  · ext1 r
    have e1 : 2 * C X * dX (mk v) * P - 2 * C (C k) * mk v * P - 4 * C X * mk v * dX P =
        C (2 * X) * (dX (mk v) * P) - C (2 * C k) * (mk v * P) - C (4 * X) * (mk v * dX P) := by
      simp only [map_mul]; rw [← c2, ← c4]; ring
    rw [coeff_derivative, coeff_mk, hv, hinv, e1, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_mul, coeff_mul, coeff_mul,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coeff_dX, coeff_dX, coeff_mk]; ring
  · ext1 r
    have e1 : (C (C k) * mk g + 2 * C X * dX (mk g)) * P + e * mk g =
        C (C k) * (mk g * P) + C (2 * X) * (dX (mk g) * P) + mk g * e := by
      simp only [map_mul]; rw [← c2]; ring
    rw [coeff_derivative, coeff_mk, hg, hinv, e1, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_mul, coeff_mul, coeff_mul,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coeff_dX, coeff_mk]; ring

end DiscreteSmoothing.Limit.Flow

#print axioms DiscreteSmoothing.Limit.Flow.flow
#print axioms DiscreteSmoothing.Limit.Flow.exists_flow
