import PaperA.Integer2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Equation (4.3): the extremal function as a sine
-/

open Complex Filter Topology Polynomial

namespace DiscreteSmoothing.Limit

/-- **Theorem 4.2, equation (4.3).** With `W` as in `integer_order`: `x^k g(x) = E sin θ(x)`,
`θ(x) = ∫_0^x u^{k-1}/√W(u²) du`, for every real `x`; and `E = k √W(0)`. (The uniqueness of `W` is part of `integer_order`; here
`W` is any real polynomial with the identity (4.2) that is positive on `[0, ∞)`.) -/
theorem sine_formula {k : ℕ} (hk : 1 ≤ k) {g : ℂ → ℂ} (hg : IsExtremal k .class1 g) {W : ℝ[X]}
    (hid : ∀ z : ℂ, (limitConst k .class1 : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2 = (k * g z + z * deriv g z) ^ 2 * evalC W (z ^ 2))
    (hpos : ∀ s : ℝ, 0 ≤ s → 0 < W.eval s) (x : ℝ) :
    x ^ k * (g x).re = limitConst k .class1 * Real.sin (∫ u in (0 : ℝ)..x, u ^ (k - 1) / Real.sqrt (W.eval (u ^ 2))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hE := limitConst_pos hk0 .class1
  set E := limitConst k .class1 with hEdef
  have hgd := hg.1.type.diff
  let D : ℂ → ℂ := fun z => k * g z + z * deriv g z
  have hDd : Differentiable ℂ D := (hgd.const_mul _).add (differentiable_id.mul hgd.deriv)
  have hWp : ∀ u : ℝ, 0 < W.eval (u ^ 2) := fun u => hpos _ (sq_nonneg u)
  have hsq : ∀ u : ℝ, 0 < Real.sqrt (W.eval (u ^ 2)) := fun u => Real.sqrt_pos.mpr (hWp u)
  have hWc : Continuous fun u : ℝ => Real.sqrt (W.eval (u ^ 2)) :=
    Real.continuous_sqrt.comp ((SmoothProof.poly_continuous W).comp (continuous_pow 2))
  let f : ℝ → ℝ := fun u => u ^ (k - 1) / Real.sqrt (W.eval (u ^ 2))
  have hfc : Continuous f := (continuous_pow _).div hWc fun u => (hsq u).ne'
  let θ : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, f u
  have hθ : ∀ x, HasDerivAt θ (f x) x := fun x => hfc.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  -- `A = x^k g/E`, `B = √W(x²) D/E` satisfy `A' = θ' B`, `B' = -θ' A`
  let A : ℝ → ℝ := fun x => x ^ k * (g x).re / E
  let B : ℝ → ℝ := fun x => Real.sqrt (W.eval (x ^ 2)) * (D x).re / E
  have hpk : ∀ x : ℝ, x ^ k = x ^ (k - 1) * x := fun x => by rw [← pow_succ]; congr 1; omega
  have hA : ∀ x, HasDerivAt A (f x * B x) x := by
    intro x
    have h3 : HasDerivAt (fun r : ℝ => (g r).re) (deriv g x).re x := (hgd x).hasDerivAt.real_of_complex
    have h4 := ((hasDerivAt_pow k x).mul h3).div_const E
    refine HasDerivAt.congr_deriv (f := A) h4 ?_
    have h5 : (D x).re = k * (g x).re + x * (deriv g x).re := by simp [D]
    simp only [f, B, h5, hpk x]
    have := (hsq x).ne'
    field_simp
  have hode : ∀ x : ℝ, (deriv D x).re * W.eval (x ^ 2) + x * (D x).re * (derivative W).eval (x ^ 2) =
      -(x ^ (2 * k - 1) * (g x).re) := by
    intro x
    have h1 := congrArg Complex.re (first_order_equation hk hgd hg.1.one hid x)
    rw [← Complex.ofReal_pow x 2, evalC_ofReal, evalC_ofReal, ← Complex.ofReal_pow] at h1
    simp only [Complex.add_re, Complex.neg_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul] at h1
    simpa [D] using h1
  have hB : ∀ x, HasDerivAt B (-(f x * A x)) x := by
    intro x
    have h1 : HasDerivAt (fun r : ℝ => W.eval (r ^ 2)) ((derivative W).eval (x ^ 2) * (2 * x)) x := by
      have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      exact (W.hasDerivAt (x ^ 2)).comp x h2
    have h2 := h1.sqrt (hWp x).ne'
    have h3 : HasDerivAt (fun r : ℝ => (D r).re) (deriv D x).re x := (hDd x).hasDerivAt.real_of_complex
    have h4 := (h2.mul h3).div_const E
    refine HasDerivAt.congr_deriv (f := B) h4 ?_
    have h5 := hode x
    have h6 : x ^ (2 * k - 1) = x ^ (k - 1) * x ^ k := by rw [← pow_add]; congr 1; omega
    rw [h6] at h5
    have h7 := (hsq x).ne'
    have h8 : Real.sqrt (W.eval (x ^ 2)) * Real.sqrt (W.eval (x ^ 2)) = W.eval (x ^ 2) := Real.mul_self_sqrt (hWp x).le
    simp only [f, A]
    set r := Real.sqrt (W.eval (x ^ 2)) with hr
    rw [← h8] at h5
    field_simp
    linear_combination h5
  have hF1 : ∀ x, A x * Real.cos (θ x) - B x * Real.sin (θ x) = A 0 * Real.cos (θ 0) - B 0 * Real.sin (θ 0) := by
    intro x
    refine is_const_of_deriv_eq_zero (f := fun x => A x * Real.cos (θ x) - B x * Real.sin (θ x)) (fun x => ?_) (fun x => ?_) x 0
    · exact (((hA x).mul (hθ x).cos).sub ((hB x).mul (hθ x).sin)).differentiableAt
    · refine (HasDerivAt.congr_deriv (f := fun x => A x * Real.cos (θ x) - B x * Real.sin (θ x))
        (((hA x).mul (hθ x).cos).sub ((hB x).mul (hθ x).sin)) ?_).deriv
      ring
  have hF2 : ∀ x, A x * Real.sin (θ x) + B x * Real.cos (θ x) = A 0 * Real.sin (θ 0) + B 0 * Real.cos (θ 0) := by
    intro x
    refine is_const_of_deriv_eq_zero (f := fun x => A x * Real.sin (θ x) + B x * Real.cos (θ x)) (fun x => ?_) (fun x => ?_) x 0
    · exact (((hA x).mul (hθ x).sin).add ((hB x).mul (hθ x).cos)).differentiableAt
    · refine (HasDerivAt.congr_deriv (f := fun x => A x * Real.sin (θ x) + B x * Real.cos (θ x))
        (((hA x).mul (hθ x).sin).add ((hB x).mul (hθ x).cos)) ?_).deriv
      ring
  have hθ0 : θ 0 = 0 := intervalIntegral.integral_same
  have hA0 : A 0 = 0 := by simp only [A]; rw [zero_pow (by omega), zero_mul, zero_div]
  have hB0 : B 0 = 1 := by
    have h1 := hid 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, show 2 * k ≠ 0 by omega, zero_mul, sub_zero,
      hg.1.one, mul_one, add_zero] at h1
    have h2 := evalC_ofReal W 0
    rw [Complex.ofReal_zero] at h2
    rw [h2] at h1
    have h3 : E ^ 2 = (k : ℝ) ^ 2 * W.eval 0 := by exact_mod_cast h1
    have h4 : (D (0 : ℝ)).re = k := by simp [D, hg.1.one]
    have h5 : E = k * Real.sqrt (W.eval 0) := by
      rw [← Real.sqrt_sq hE.le, h3, Real.sqrt_mul (by positivity), Real.sqrt_sq hk0.le]
    simp only [B, h4]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, div_eq_one_iff_eq hE.ne', h5]; ring
  have h1 := hF1 x
  have h2 := hF2 x
  rw [hθ0, hA0, hB0, Real.sin_zero, Real.cos_zero] at h1 h2
  have h3 : A x = Real.sin (θ x) := by
    linear_combination Real.cos (θ x) * h1 + Real.sin (θ x) * h2 - A x * Real.sin_sq_add_cos_sq (θ x)
  have h4 : x ^ k * (g x).re = E * A x := by simp only [A]; field_simp
  rw [h4, h3]

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.sine_formula
