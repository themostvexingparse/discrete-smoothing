import DiscreteSmoothing.Ruleset

/-!
# The closed form of `C_{4,1,1}` (Section 8.2)
-/

open Polynomial

namespace DiscreteSmoothing.Limit

/-- The integer identity of Section 8.2 for `k = 4`, `n = 1`. -/
theorem order_four_identity (t y : ℝ) : 729 * t ^ 4 * (t - y) ^ 2 - 16 * y ^ 6 =
    (3 * t - 2 * y) ^ 2 * (81 * t ^ 4 - 54 * t ^ 3 * y - 27 * t ^ 2 * y ^ 2 - 12 * t * y ^ 3 - 4 * y ^ 4) := by ring

/-- The boundary condition at `t = 1`. -/
theorem order_four_boundary (y : ℝ) :
    81 - 54 * y - 27 * y ^ 2 - 12 * y ^ 3 - 4 * y ^ 4 = -(y + 3) * (4 * y ^ 3 + 27 * y - 27) := by ring

/-- The integer identity for `k = 8`, `n = 1` in the second class. -/
theorem order_eight_identity (t : ℝ) :
    3125 * t ^ 4 * (1 - t) - 256 = -(5 * t - 4) ^ 2 * (125 * t ^ 3 + 75 * t ^ 2 + 40 * t + 16) := by ring

/-- Cardano's number `y = (3/2)((1 + √2)^{1/3} - (√2 - 1)^{1/3})`. -/
noncomputable def cardano : ℝ := 3 / 2 * ((1 + Real.sqrt 2) ^ (1 / 3 : ℝ) - (Real.sqrt 2 - 1) ^ (1 / 3 : ℝ))

lemma cardano_root : 4 * cardano ^ 3 + 27 * cardano - 27 = 0 ∧ 0 < cardano ∧ cardano < 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set u := (1 + Real.sqrt 2) ^ (1 / 3 : ℝ) with hu
  set v := (Real.sqrt 2 - 1) ^ (1 / 3 : ℝ) with hv
  have hu3 : u ^ 3 = 1 + Real.sqrt 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hv3 : v ^ 3 = Real.sqrt 2 - 1 := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have huv : u * v = 1 := by
    rw [hu, hv, ← Real.mul_rpow (by positivity) (by linarith)]
    have : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by nlinarith
    rw [this, Real.one_rpow]
  have hroot : 4 * cardano ^ 3 + 27 * cardano - 27 = 0 := by
    have e : cardano = 3 / 2 * (u - v) := rfl
    rw [e]
    linear_combination (27 / 2) * hu3 - (27 / 2) * hv3 - (81 / 2) * (u - v) * huv
  refine ⟨hroot, ?_, ?_⟩
  · by_contra h; push Not at h
    nlinarith [sq_nonneg cardano, mul_nonneg (sq_nonneg cardano) (neg_nonneg.mpr h)]
  · by_contra h; push Not at h
    nlinarith [sq_nonneg cardano, mul_nonneg (sq_nonneg cardano) (by linarith : 0 ≤ cardano)]

/-- **`C_{4,1,1} = (64/27) y²`** with Cardano's `y`, attained by exactly one kernel (Section 8.2). -/
theorem order_four_width_one : ∀ u : ℤ → ℝ, IsClass1Kernel 1 u →
    64 / 27 * cardano ^ 2 ≤ smoothingRatio 4 1 u ∧
      (smoothingRatio 4 1 u = 64 / 27 * cardano ^ 2 ↔
        u = kernelFromPoly 1 (C ((X - C cardano : ℝ[X]).eval 0)⁻¹ * (X - C cardano))) := by
  obtain ⟨hr, h0, h1⟩ := cardano_root
  set y := cardano with hy
  have hroots : HasAllRootsInOpenUnitInterval 1 (X - C y : ℝ[X]) := by
    refine ⟨fun _ => y, fun i j hij => absurd hij (by omega), fun _ => ⟨h0, h1⟩, by simp⟩
  have key := (ruleset_class1 4 (by norm_num) 1 le_rfl).2 (X - C y)
    (C (1 / 4 * (1 / 729)) * (81 * X ^ 4 - 54 * X ^ 3 * C y - 27 * X ^ 2 * C y ^ 2 - 12 * X * C y ^ 3 - 4 * C y ^ 4))
    (16 * y ^ 6 / 729) (monic_X_sub_C y) (natDegree_X_sub_C y) hroots ?_ ?_
  · obtain ⟨_, _, h2, h3⟩ := key
    have e : (2 : ℝ) ^ 4 * Real.sqrt (16 * y ^ 6 / 729) / |(X - C y : ℝ[X]).eval 0| = 64 / 27 * y ^ 2 := by
      have e1 : 16 * y ^ 6 / 729 = (4 * y ^ 3 / 27) ^ 2 := by ring
      rw [e1, Real.sqrt_sq (by positivity)]
      simp only [eval_sub, eval_X, eval_C, zero_sub, abs_neg, abs_of_pos h0]
      field_simp; ring
    rw [e] at h2 h3
    exact fun u hu => ⟨h2 u hu, h3 u hu⟩
  · refine Polynomial.funext fun t => ?_
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C, eval_add, derivative_sub, derivative_X, derivative_C, eval_one,
      sub_zero, eval_ofNat]
    push_cast
    linear_combination (1 / 729) * order_four_identity t y
  · simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C, eval_ofNat]
    linear_combination (1 / 4 * (1 / 729)) * order_four_boundary y - (1 / 4 * (1 / 729)) * (y + 3) * hr

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.order_four_width_one
