import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-!
# Power series that converge in the unit disc

`Conv f` says that the complex power series `f` converges absolutely in the open unit disc, and `val f x` is its sum. The result
is `quotient_bound`: if every zero of `B` in the disc is simple and is a zero of `A`, then the coefficients of the formal quotient
`A / B` are `O(2^j)`.
-/

open PowerSeries Filter Topology Metric

namespace DiscreteSmoothing.Limit

/-- `f` converges absolutely in the open unit disc. -/
def Conv (f : ℂ⟦X⟧) : Prop := ∀ x : ℂ, ‖x‖ < 1 → Summable fun j => ‖coeff j f * x ^ j‖

/-- The sum of `f` at `x`. -/
noncomputable def val (f : ℂ⟦X⟧) (x : ℂ) : ℂ := ∑' j, coeff j f * x ^ j

lemma Conv.hasSum {f : ℂ⟦X⟧} (h : Conv f) {x : ℂ} (hx : ‖x‖ < 1) : HasSum (fun j => coeff j f * x ^ j) (val f x) :=
  (h x hx).of_norm.hasSum

lemma conv_of_bound {f : ℂ⟦X⟧} {K : ℝ} (h : ∀ j, ‖coeff j f‖ ≤ K) : Conv f := by
  intro x hx
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left K)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (h j) (by positivity)

lemma Conv.add {f g : ℂ⟦X⟧} (hf : Conv f) (hg : Conv g) : Conv (f + g) := by
  intro x hx
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) ((hf x hx).add (hg x hx))
  rw [map_add, add_mul]; exact norm_add_le _ _

lemma val_add {f g : ℂ⟦X⟧} (hf : Conv f) (hg : Conv g) {x : ℂ} (hx : ‖x‖ < 1) : val (f + g) x = val f x + val g x := by
  have := (hf.hasSum hx).add (hg.hasSum hx)
  rw [← this.tsum_eq]
  exact tsum_congr fun j => by rw [map_add, add_mul]

lemma mul_term (f g : ℂ⟦X⟧) (x : ℂ) (n : ℕ) : coeff n (f * g) * x ^ n =
    ∑ p ∈ Finset.antidiagonal n, (coeff p.1 f * x ^ p.1) * (coeff p.2 g * x ^ p.2) := by
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]; ring

lemma Conv.mul {f g : ℂ⟦X⟧} (hf : Conv f) (hg : Conv g) : Conv (f * g) := by
  intro x hx
  have := summable_norm_sum_mul_antidiagonal_of_summable_norm (hf x hx) (hg x hx)
  exact this.congr fun n => by rw [mul_term]

lemma val_mul {f g : ℂ⟦X⟧} (hf : Conv f) (hg : Conv g) {x : ℂ} (hx : ‖x‖ < 1) : val (f * g) x = val f x * val g x := by
  unfold val
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hf x hx) (hg x hx)]
  exact tsum_congr fun n => mul_term f g x n

lemma conv_poly (p : Polynomial ℂ) : Conv (p : ℂ⟦X⟧) := by
  intro x _
  refine summable_of_ne_finset_zero (s := Finset.range (p.natDegree + 1)) fun j hj => ?_
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hj)]; simp

lemma val_poly (p : Polynomial ℂ) (x : ℂ) : val (p : ℂ⟦X⟧) x = p.eval x := by
  unfold val
  rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1)) fun j hj => by
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hj)]; simp]
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => by rw [Polynomial.coeff_coe]

lemma conv_C (c : ℂ) : Conv (C c) := by simpa using conv_poly (Polynomial.C c)

lemma conv_X_pow (n : ℕ) : Conv (X ^ n) := by simpa using conv_poly (Polynomial.X ^ n)

lemma val_C (c x : ℂ) : val (C c) x = c := by simpa using val_poly (Polynomial.C c) x

lemma val_X_pow (n : ℕ) (x : ℂ) : val (X ^ n) x = x ^ n := by simpa using val_poly (Polynomial.X ^ n) x

lemma Conv.key {f : ℂ⟦X⟧} (hf : Conv f) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    Summable fun j : ℕ => (j : ℝ) * ‖coeff j f‖ * r ^ (j - 1) := by
  obtain ⟨s, hrs, hs1⟩ := exists_between hr
  have hs0 : 0 < s := hr0.trans hrs
  have h1 := hf (s : ℂ) (by simpa [abs_of_pos hs0] using hs1)
  have h2 : Tendsto (fun j : ℕ => (j : ℝ) * (r / s) ^ j) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by positivity) ((div_lt_one hs0).mpr hrs)
  obtain ⟨B, hB⟩ := h2.bddAbove_range
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (h1.mul_left (B / r))
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have : 0 ≤ B := by have := hB ⟨0, rfl⟩; simpa using this
    simp only [Nat.cast_zero, zero_mul]; positivity
  · have h3 : (j : ℝ) * (r / s) ^ j ≤ B := hB ⟨j, rfl⟩
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    have h4 : (j : ℝ) * ‖coeff j f‖ * r ^ (j - 1) = ((j : ℝ) * (r / s) ^ j) / r * (‖coeff j f‖ * s ^ j) := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [div_pow, Nat.add_sub_cancel, pow_succ r]; field_simp
    rw [h4]; gcongr

lemma Conv.deriv {f : ℂ⟦X⟧} (hf : Conv f) : Conv (d⁄dX f) := by
  intro y hy
  obtain ⟨r, hyr, hr1⟩ := exists_between hy
  have hr0 : 0 < r := (norm_nonneg y).trans_lt hyr
  have h1 := (summable_nat_add_iff 1).mpr (hf.key hr0 hr1)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) h1
  rw [coeff_derivative, norm_mul, norm_mul, norm_pow, Nat.add_sub_cancel]
  have h2 : ‖((j : ℂ) + 1)‖ = ((j + 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_succ, Complex.norm_natCast]
  rw [h2, mul_comm ‖_‖ (((j + 1 : ℕ) : ℝ))]; gcongr

/-- Termwise differentiation for a plain sequence of coefficients. -/
lemma hasDerivAt_seq (a : ℕ → ℂ) {r : ℝ} (hr0 : 0 < r) (hs : Summable fun j : ℕ => (j : ℝ) * ‖a j‖ * r ^ (j - 1)) {x : ℂ} (hx : ‖x‖ < r) :
    HasDerivAt (fun y : ℂ => ∑' j, a j * y ^ j) (∑' j : ℕ, a j * ((j : ℂ) * x ^ (j - 1))) x := by
  have h1 : ∀ (j : ℕ) (y : ℂ), y ∈ ball (0 : ℂ) r → HasDerivAt (fun y : ℂ => a j * y ^ j) (a j * ((j : ℂ) * y ^ (j - 1))) y :=
    fun j y _ => (hasDerivAt_pow j y).const_mul (a j)
  have h2 : ∀ (j : ℕ) (y : ℂ), y ∈ ball (0 : ℂ) r → ‖a j * ((j : ℂ) * y ^ (j - 1))‖ ≤ (j : ℝ) * ‖a j‖ * r ^ (j - 1) := by
    intro j y hy
    rw [mem_ball_zero_iff] at hy
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    calc ‖a j‖ * ((j : ℝ) * ‖y‖ ^ (j - 1)) = (j : ℝ) * ‖a j‖ * ‖y‖ ^ (j - 1) := by ring
      _ ≤ _ := by gcongr
  have h3 : Summable fun j : ℕ => a j * (0 : ℂ) ^ j :=
    summable_of_ne_finset_zero (s := {0}) fun j hj => by
      have : j ≠ 0 := by simpa using hj
      simp [this]
  exact hasDerivAt_tsum_of_isPreconnected (g := fun j (y : ℂ) => a j * y ^ j) (g' := fun j (y : ℂ) => a j * ((j : ℂ) * y ^ (j - 1)))
    hs isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected h1 h2 (mem_ball_self hr0) h3 (mem_ball_zero_iff.mpr hx)

/-- The derivative of the sum is the sum of the derivative. -/
lemma Conv.hasDerivAt {f : ℂ⟦X⟧} (hf : Conv f) {x : ℂ} (hx : ‖x‖ < 1) : HasDerivAt (val f) (val (d⁄dX f) x) x := by
  obtain ⟨r, hxr, hr1⟩ := exists_between hx
  have hr0 : 0 < r := (norm_nonneg x).trans_lt hxr
  have h1 := hasDerivAt_seq (fun j => coeff j f) hr0 (hf.key hr0 hr1) hxr
  have h2 : ∑' j : ℕ, coeff j f * ((j : ℂ) * x ^ (j - 1)) = val (d⁄dX f) x := by
    have h3 : Summable fun j : ℕ => coeff j f * ((j : ℂ) * x ^ (j - 1)) := by
      refine (summable_nat_add_iff 1).mp ((hf.deriv x hx).of_norm.congr fun j => ?_)
      rw [coeff_derivative, Nat.add_sub_cancel]; push_cast; ring
    rw [h3.tsum_eq_zero_add]
    unfold val
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    exact tsum_congr fun j => by rw [coeff_derivative, Nat.add_sub_cancel]; push_cast; ring
  rw [h2] at h1; exact h1

lemma Conv.differentiableOn {f : ℂ⟦X⟧} (hf : Conv f) : DifferentiableOn ℂ (val f) (ball 0 1) := fun x hx =>
  (hf.hasDerivAt (by simpa using hx)).differentiableAt.differentiableWithinAt

/-- A function holomorphic in the unit disc is the sum of a power series. -/
lemma exists_series {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (ball 0 1)) : ∃ f : ℂ⟦X⟧, Conv f ∧ ∀ x, ‖x‖ < 1 → val f x = p x := by
  have h : ∀ x : ℂ, ‖x‖ < 1 → HasSum (fun j => coeff j (mk fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n p 0) * x ^ j) (p x) := by
    intro x hx
    have := Complex.hasSum_taylorSeries_on_ball hp (z := x) (by simpa using hx)
    refine this.congr_fun fun j => ?_
    simp only [coeff_mk, sub_zero, smul_eq_mul]; ring
  exact ⟨_, fun x hx => (h x hx).summable.norm, fun x hx => (h x hx).tsum_eq⟩

/-- The coefficients are determined by the sum. -/
lemma series_unique {f : ℂ⟦X⟧} (hf : Conv f) (h : ∀ x : ℂ, ‖x‖ < 1 → val f x = 0) : f = 0 := by
  by_contra h0
  obtain ⟨g, hg⟩ : X ^ f.order.toNat ∣ f := X_pow_order_dvd
  set m := f.order.toNat with hm
  have hgc : ∀ j, coeff j g = coeff (j + m) f := fun j => by
    conv_rhs => rw [hg]
    rw [coeff_X_pow_mul]
  have hg0 : coeff 0 g ≠ 0 := by
    rw [hgc, zero_add]; exact coeff_order h0
  have hgC : Conv g := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
      have : j ≠ 0 := by simpa using hj
      simp [this]
    · refine (((summable_nat_add_iff m).mpr (hf x hx)).mul_left (‖x‖ ^ m)⁻¹).congr fun j => ?_
      have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      rw [hgc, norm_mul, norm_mul, norm_pow, norm_pow, pow_add]; field_simp
  have h1 : ∀ x : ℂ, ‖x‖ < 1 → x ≠ 0 → val g x = 0 := by
    intro x hx hx0
    have h2 := h x hx
    rw [hg, val_mul (conv_X_pow m) hgC hx, val_X_pow] at h2
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero m hx0)
  have h2 : ContinuousAt (val g) 0 := (hgC.hasDerivAt (x := 0) (by simp)).continuousAt
  have h3 : val g 0 = 0 := by
    have h4 : Tendsto (val g) (𝓝[≠] 0) (𝓝 (val g 0)) := h2.tendsto.mono_left nhdsWithin_le_nhds
    have h5 : Tendsto (val g) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      have h6 : ∀ᶠ x : ℂ in 𝓝[≠] 0, ‖x‖ < 1 :=
        nhdsWithin_le_nhds (by filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with x hx; simpa using hx)
      filter_upwards [h6, self_mem_nhdsWithin] with x hx hx0
      exact (h1 x hx hx0).symm
    exact tendsto_nhds_unique h4 h5
  have h4 : val g 0 = coeff 0 g := by
    unfold val
    rw [tsum_eq_single 0 fun j hj => by simp [hj]]; simp
  exact hg0 (h4 ▸ h3)

/-- A quotient of holomorphic functions is holomorphic if every zero of the denominator is simple and a zero of the numerator. -/
lemma quotient_differentiable {a b : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U)
    (h : ∀ x ∈ U, b x = 0 → a x = 0 ∧ deriv b x ≠ 0) :
    ∃ p : ℂ → ℂ, DifferentiableOn ℂ p U ∧ ∀ x ∈ U, b x * p x = a x := by
  classical
  refine ⟨fun x => if b x = 0 then deriv a x / deriv b x else a x / b x, fun x hx => ?_, fun x hx => ?_⟩
  · have hUx := hU.mem_nhds hx
    have hbc : ContinuousAt b x := (hb.differentiableAt hUx).continuousAt
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h0 : b x = 0
    · obtain ⟨h1, h2⟩ := h x hx h0
      have hda : DifferentiableAt ℂ (dslope a x) x := ((Complex.differentiableOn_dslope hUx).mpr ha).differentiableAt hUx
      have hdb : DifferentiableAt ℂ (dslope b x) x := ((Complex.differentiableOn_dslope hUx).mpr hb).differentiableAt hUx
      have h3 : dslope b x x ≠ 0 := by rw [dslope_same]; exact h2
      refine (hda.div hdb h3).congr_of_eventuallyEq ?_
      filter_upwards [hdb.continuousAt.eventually_ne h3] with y hy
      by_cases hyx : y = x
      · subst hyx; simp [h0, dslope_same]
      · have h4 : b y ≠ 0 := by
          rw [dslope_of_ne _ hyx, slope_def_field, h0, sub_zero] at hy
          intro h5; rw [h5, zero_div] at hy; exact hy rfl
        simp only [h4, ite_false, Pi.div_apply]
        rw [dslope_of_ne _ hyx, dslope_of_ne _ hyx, slope_def_field, slope_def_field, h0, h1, sub_zero, sub_zero]
        have h5 : y - x ≠ 0 := sub_ne_zero.mpr hyx
        field_simp
    · refine ((ha.differentiableAt hUx).div (hb.differentiableAt hUx) h0).congr_of_eventuallyEq ?_
      filter_upwards [hbc.eventually_ne h0] with y hy
      simp [hy]
  · by_cases h0 : b x = 0
    · simp [h0, (h x hx h0).1]
    · simp only [h0, ite_false]; field_simp

/-- If every zero of `B` in the unit disc is simple and a zero of `A`, there is a power series `p` with `B p = A` that converges
in the unit disc; its coefficients are `O(2^j)`. -/
theorem quotient_bound {A B : ℂ⟦X⟧} (hA : Conv A) (hB : Conv B)
    (h : ∀ x : ℂ, ‖x‖ < 1 → val B x = 0 → val A x = 0 ∧ val (d⁄dX B) x ≠ 0) :
    ∃ p : ℂ⟦X⟧, B * p = A ∧ ∃ K : ℝ, ∀ j, ‖coeff j p‖ ≤ K * 2 ^ j := by
  obtain ⟨q, hq, hq2⟩ := quotient_differentiable isOpen_ball hA.differentiableOn hB.differentiableOn fun x hx hx0 => by
    have hx' : ‖x‖ < 1 := by simpa using hx
    rw [(hB.hasDerivAt hx').deriv]; exact h x hx' hx0
  obtain ⟨p, hp, hp2⟩ := exists_series hq
  refine ⟨p, ?_, ?_⟩
  · have hneg : Conv (C (-1) * A) := (conv_C _).mul hA
    have h1 : B * p + C (-1) * A = 0 := series_unique ((hB.mul hp).add hneg) fun x hx => by
      rw [val_add (hB.mul hp) hneg hx, val_mul hB hp hx, val_mul (conv_C _) hA hx, val_C, hp2 x hx, hq2 x (by simpa using hx)]
      ring
    have h2 : (C (-1) : ℂ⟦X⟧) = -1 := by rw [map_neg, map_one]
    rw [h2] at h1; linear_combination h1
  · have h1 := hp (1 / 2) (by norm_num)
    obtain ⟨K, hK⟩ := h1.tendsto_atTop_zero.bddAbove_range
    refine ⟨K, fun j => ?_⟩
    have h2 : ‖coeff j p * (1 / 2) ^ j‖ ≤ K := hK ⟨j, rfl⟩
    rw [norm_mul, norm_pow] at h2
    have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h3, one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h2
    exact h2

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.quotient_bound
