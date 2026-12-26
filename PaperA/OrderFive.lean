import DiscreteSmoothing.Ruleset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The constant `C_{5,2,1}` (Section 8.2)
-/

open Polynomial Set

namespace DiscreteSmoothing.Limit

/-- The cubic for `q`. -/
def A52 (q : ℝ) : ℝ := 3645 * q ^ 3 - 19926 * q ^ 2 + 14553 * q - 2401

/-- The quintic for `z`. -/
def J52 (q z : ℝ) : ℝ := 19683 * z ^ 5 - 8748 * z ^ 4 + (17496 * q - 5832) * z ^ 3 + (14580 * q - 3780) * z ^ 2 +
  (-5832 * q ^ 2 + 11016 * q - 2352) * z - 7452 * q ^ 2 + 7476 * q - 1372

lemma A52_mono {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 0.2411) : A52 a < A52 b := by
  have h : A52 b - A52 a = (b - a) * (3645 * (a ^ 2 + a * b + b ^ 2) - 19926 * (a + b) + 14553) := by unfold A52; ring
  have h1 : 0 < 3645 * (a ^ 2 + a * b + b ^ 2) - 19926 * (a + b) + 14553 := by
    have hb0 : 0 < b := ha.trans hab
    have : 0 ≤ a ^ 2 + a * b + b ^ 2 := by positivity
    norm_num at hb; linarith
  have := mul_pos (sub_pos.mpr hab) h1
  linarith

lemma J52_mono {q : ℝ} (hq : q ∈ Ioo (0.241 : ℝ) 0.2411) : StrictMonoOn (J52 q) (Icc 0.6 0.65) := by
  obtain ⟨hq1, hq2⟩ := hq
  have hd : ∀ z, HasDerivAt (J52 q) (19683 * (5 * z ^ 4) - 8748 * (4 * z ^ 3) + (17496 * q - 5832) * (3 * z ^ 2) + (14580 * q - 3780) * (2 * z) +
      (-5832 * q ^ 2 + 11016 * q - 2352)) z := fun z => by
    have h5 : HasDerivAt (fun z : ℝ => z ^ 5) (5 * z ^ 4) z := by simpa using hasDerivAt_pow 5 z
    have h4 : HasDerivAt (fun z : ℝ => z ^ 4) (4 * z ^ 3) z := by simpa using hasDerivAt_pow 4 z
    have h3 : HasDerivAt (fun z : ℝ => z ^ 3) (3 * z ^ 2) z := by simpa using hasDerivAt_pow 3 z
    have h2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    have h := ((((((h5.const_mul 19683).sub (h4.const_mul 8748)).add (h3.const_mul (17496 * q - 5832))).add
      (h2.const_mul (14580 * q - 3780))).add ((hasDerivAt_id z).const_mul (-5832 * q ^ 2 + 11016 * q - 2352))).sub_const
      (7452 * q ^ 2 - 7476 * q + 1372))
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [J52, Pi.add_apply, Pi.sub_apply, id]; ring
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun z _ => (hd z).continuousAt.continuousWithinAt) fun z hz => ?_
  rw [interior_Icc] at hz
  obtain ⟨hz1, hz2⟩ := hz
  rw [(hd z).deriv]
  norm_num at hq1 hq2 hz1 hz2
  have h1 : 14000 ≤ 98415 * z ^ 2 - 34992 * z := by nlinarith
  have h2 : (9 / 25 : ℝ) ≤ z ^ 2 := by nlinarith
  have h3 : 9000 * z ^ 2 ≤ (98415 * z ^ 2 - 34992 * z + (52488 * q - 17496)) * z ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg z)
  have h4 : -600 ≤ (29160 * q - 7560) * z := by nlinarith
  have h5 : -100 ≤ -5832 * q ^ 2 + 11016 * q - 2352 := by nlinarith
  nlinarith

/-- The division identity: with `s = z t`. -/
lemma order_five_identity (q s : ℝ) : 1594323 * (s ^ 5 * (s ^ 2 - s + q) ^ 2) = (9 * s ^ 2 - 7 * s + 5 * q) ^ 2 * J52 q s +
    100 * q ^ 2 * (1863 * q ^ 2 - 1869 * q + 343) + A52 q * (40 * q * s - 28 * s ^ 2 + 24 * s ^ 3) := by
  unfold J52 A52; ring

lemma A52_root : ∃ q ∈ Ioo (0.24100502211268002 : ℝ) 0.24100502211268003, A52 q = 0 := by
  have hc : ContinuousOn A52 (Icc 0.24100502211268002 0.24100502211268003) := by unfold A52; fun_prop
  exact intermediate_value_Ioo (by norm_num) hc ⟨by unfold A52; norm_num, by unfold A52; norm_num⟩

lemma J52_root {q : ℝ} (hq : q ∈ Ioo (0.24100502211268002 : ℝ) 0.24100502211268003) :
    ∃ z ∈ Ioo (0.620503113648664 : ℝ) 0.620503113648665, J52 q z = 0 := by
  have hc : ContinuousOn (J52 q) (Icc 0.620503113648664 0.620503113648665) := by unfold J52; fun_prop
  obtain ⟨h1, h2⟩ := hq
  refine intermediate_value_Ioo (by norm_num) hc ⟨?_, ?_⟩
  · unfold J52; norm_num at h1 h2 ⊢; nlinarith
  · unfold J52; norm_num at h1 h2 ⊢; nlinarith

/-- **`C_{5,2,1}`** (Section 8.2). `q` is the only root of the cubic in `(0.241, 0.2411)`, `z` the only root of `J(q, ·)` in
`(3/5, 13/20)`; the constant is `32 √(100 (1863 q² - 1869 q + 343)/(1594323 z⁵)) = 0.733730437749...`, attained by exactly one kernel, the
one of `Q = t² - t/z + q/z²`. -/
theorem order_five_width_two : ∃ q z C₀ : ℝ,
    (q ∈ Ioo (0.241 : ℝ) 0.2411 ∧ A52 q = 0 ∧ ∀ q' ∈ Ioo (0.241 : ℝ) 0.2411, A52 q' = 0 → q' = q) ∧
    (z ∈ Ioo (3 / 5 : ℝ) (13 / 20) ∧ J52 q z = 0 ∧ ∀ z' ∈ Ioo (3 / 5 : ℝ) (13 / 20), J52 q z' = 0 → z' = z) ∧
    |q - 0.241005022113| < 1e-12 ∧ |z - 0.620503113649| < 1e-12 ∧
    C₀ = 32 * Real.sqrt (100 * (1863 * q ^ 2 - 1869 * q + 343) / (1594323 * z ^ 5)) ∧ |C₀ - 0.733730437749| < 1e-12 ∧
    ∀ u : ℤ → ℝ, IsClass1Kernel 2 u → C₀ ≤ smoothingRatio 5 2 u ∧
      (smoothingRatio 5 2 u = C₀ ↔ u = kernelFromPoly 2 (C ((X ^ 2 - C (1 / z) * X + C (q / z ^ 2) : ℝ[X]).eval 0)⁻¹ *
        (X ^ 2 - C (1 / z) * X + C (q / z ^ 2)))) := by
  obtain ⟨q, hq, hA⟩ := A52_root
  obtain ⟨z, hz, hJ⟩ := J52_root hq
  have hq' : q ∈ Ioo (0.241 : ℝ) 0.2411 := ⟨lt_trans (by norm_num) hq.1, lt_trans hq.2 (by norm_num)⟩
  have hz' : z ∈ Ioo (3 / 5 : ℝ) (13 / 20) := ⟨lt_trans (by norm_num) hz.1, lt_trans hz.2 (by norm_num)⟩
  have hq0 : 0 < q := lt_trans (by norm_num) hq'.1
  have hz0 : 0 < z := lt_trans (by norm_num) hz'.1
  refine ⟨q, z, 32 * Real.sqrt (100 * (1863 * q ^ 2 - 1869 * q + 343) / (1594323 * z ^ 5)), ⟨hq', hA, fun q' h h0 => ?_⟩,
    ⟨hz', hJ, fun z' h h0 => ?_⟩, ?_, ?_, rfl, ?_, ?_⟩
  · rcases lt_trichotomy q' q with h1 | h1 | h1
    · have := A52_mono (lt_trans (by norm_num) h.1) h1 hq'.2; rw [h0, hA] at this; exact absurd this (lt_irrefl _)
    · exact h1
    · have := A52_mono hq0 h1 h.2; rw [h0, hA] at this; exact absurd this (lt_irrefl _)
  · have hm : ∀ w ∈ Ioo (3 / 5 : ℝ) (13 / 20), w ∈ Icc (0.6 : ℝ) 0.65 := fun w hw => ⟨by have := hw.1; norm_num at this ⊢; linarith,
      by have := hw.2; norm_num at this ⊢; linarith⟩
    exact (J52_mono hq').injOn (hm z' h) (hm z hz') (by rw [h0, hJ])
  · obtain ⟨h1, h2⟩ := hq
    rw [abs_lt]; norm_num at h1 h2 ⊢; constructor <;> linarith
  · obtain ⟨h1, h2⟩ := hz
    rw [abs_lt]; norm_num at h1 h2 ⊢; constructor <;> linarith
  · -- the decimals
    have hz5l : (0.620503113648664 : ℝ) ^ 5 < z ^ 5 := pow_lt_pow_left₀ hz.1 (by norm_num) (by norm_num)
    have hz5u : z ^ 5 < (0.620503113648665 : ℝ) ^ 5 := pow_lt_pow_left₀ hz.2 hz0.le (by norm_num)
    have hE1 : 1863 * q ^ 2 - 1869 * q + 343 < 1863 * (0.24100502211268002 : ℝ) ^ 2 - 1869 * 0.24100502211268002 + 343 := by
      obtain ⟨h1, h2⟩ := hq; norm_num at h1 h2 ⊢; nlinarith
    have hE2 : 1863 * (0.24100502211268003 : ℝ) ^ 2 - 1869 * 0.24100502211268003 + 343 < 1863 * q ^ 2 - 1869 * q + 343 := by
      obtain ⟨h1, h2⟩ := hq; norm_num at h1 h2 ⊢; nlinarith
    have hden : (0 : ℝ) < 1594323 * z ^ 5 := by positivity
    have hlo : ((0.733730437749 - 1e-12) / 32 : ℝ) < Real.sqrt (100 * (1863 * q ^ 2 - 1869 * q + 343) / (1594323 * z ^ 5)) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [lt_div_iff₀ hden]
      norm_num at hE2 hz5u ⊢; linarith
    have hhi : Real.sqrt (100 * (1863 * q ^ 2 - 1869 * q + 343) / (1594323 * z ^ 5)) < (0.733730437749 + 1e-12) / 32 := by
      rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hden]
      norm_num at hE1 hz5l ⊢; linarith
    rw [abs_lt]
    norm_num at hlo hhi ⊢
    constructor <;> linarith
  · -- the extremal polynomial
    set ρ := Real.sqrt (1 - 4 * q) with hρ
    have h14 : 0 < 1 - 4 * q := by have := hq'.2; norm_num at this; linarith
    have hρ0 : 0 < ρ := Real.sqrt_pos.mpr h14
    have hρ2 : ρ ^ 2 = 1 - 4 * q := Real.sq_sqrt h14.le
    have hρ1 : ρ < 0.19 := by
      rw [hρ, Real.sqrt_lt' (by norm_num)]; have := hq.1; norm_num at this ⊢; linarith
    norm_num at hρ1
    set Q : ℝ[X] := X ^ 2 - C (1 / z) * X + C (q / z ^ 2) with hQ
    have hz1 := hz'.1
    have hfac : Q = ∏ i : Fin 2, (X - C ((![(1 - ρ) / (2 * z), (1 + ρ) / (2 * z)] : Fin 2 → ℝ) i)) := by
      rw [Fin.prod_univ_two]
      refine Polynomial.funext fun t => ?_
      simp only [hQ, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      linear_combination hρ2
    have hroots : HasAllRootsInOpenUnitInterval 2 Q := by
      refine ⟨_, ?_, ?_, hfac⟩
      · intro i j hij
        have hi : i = 0 := by omega
        have hj : j = 1 := by omega
        subst hi hj
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        gcongr; linarith
      · intro i
        fin_cases i
        · change 0 < (1 - ρ) / (2 * z) ∧ (1 - ρ) / (2 * z) < 1
          exact ⟨div_pos (by linarith) (by positivity), by rw [div_lt_one (by positivity)]; linarith⟩
        · change 0 < (1 + ρ) / (2 * z) ∧ (1 + ρ) / (2 * z) < 1
          exact ⟨div_pos (by linarith) (by positivity), by rw [div_lt_one (by positivity)]; linarith⟩
    have hmon : Q.Monic := by rw [hfac]; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hdeg : Q.natDegree = 2 := by rw [hfac, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
    set E := 1863 * q ^ 2 - 1869 * q + 343 with hE
    have key := (ruleset_class1 5 (by norm_num) 2 (by norm_num)).2 Q
      (C (1 / (1594323 * z ^ 5)) * (C 19683 * (C z * X) ^ 5 - C 8748 * (C z * X) ^ 4 + C (17496 * q - 5832) * (C z * X) ^ 3 +
        C (14580 * q - 3780) * (C z * X) ^ 2 + C (-5832 * q ^ 2 + 11016 * q - 2352) * (C z * X) - C (7452 * q ^ 2 - 7476 * q + 1372)))
      (100 * q ^ 2 * E / (1594323 * z ^ 9)) hmon hdeg hroots ?_ ?_
    · obtain ⟨_, _, h2, h3⟩ := key
      have e0 : Q.eval 0 = q / z ^ 2 := by simp [hQ]
      have e : (2 : ℝ) ^ 5 * Real.sqrt (100 * q ^ 2 * E / (1594323 * z ^ 9)) / |Q.eval 0| =
          32 * Real.sqrt (100 * E / (1594323 * z ^ 5)) := by
        have e1 : 100 * q ^ 2 * E / (1594323 * z ^ 9) = (q / z ^ 2) ^ 2 * (100 * E / (1594323 * z ^ 5)) := by field_simp
        have hqz : 0 < q / z ^ 2 := by positivity
        rw [e0, abs_of_pos hqz, e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hqz.le]
        rw [← mul_assoc, mul_right_comm, mul_div_cancel_right₀ _ hqz.ne']; norm_num
      rw [e] at h2 h3
      exact fun u hu => ⟨h2 u hu, h3 u hu⟩
    · refine Polynomial.funext fun t => ?_
      have hid := order_five_identity q (z * t)
      rw [hA, zero_mul, add_zero] at hid
      unfold J52 at hid
      simp only [hQ, eval_mul, eval_pow, eval_X, eval_sub, eval_C, eval_add, derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
        derivative_X, derivative_C, eval_one, eval_zero, zero_mul, zero_add, add_zero, mul_one, eval_natCast, Nat.cast_ofNat, eval_ofNat]
      field_simp
      simp only [hE]
      push_cast
      linear_combination hid
    · unfold J52 at hJ
      simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C, eval_add, mul_one]
      refine mul_eq_zero_of_right _ ?_
      linear_combination hJ

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.order_five_width_two
