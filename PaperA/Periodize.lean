import PaperA.ExpType
import DiscreteSmoothing.Main
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The part of the Paley–Wiener theorem that is needed, and periodization

If `f` is entire of exponential type at most `σ` and `(1 + x²)|f(x)|` is bounded on the real line, its Fourier integral
vanishes at every frequency `w` with `2π|w| ≥ σ`, the endpoints included (shift the line of integration). By Poisson
summation the periodization `∑_l f(x + l)` is then a trigonometric polynomial.
-/

open Complex Filter Topology MeasureTheory
open scoped FourierTransform

namespace DiscreteSmoothing.Limit

variable {σ : ℝ} {f : ℂ → ℂ}

/-- `(1 + x²)|f(x)| ≤ K` on the real line gives decay on every horizontal line. -/
lemma decay_plane (hσ : 0 ≤ σ) (h : ExpTypeLE σ f) {K : ℝ} (hK : ∀ x : ℝ, (1 + x ^ 2) * ‖f x‖ ≤ K) (x y : ℝ) :
    ‖f (x + y * I)‖ ≤ 2 * K * Real.exp (σ * |y|) * (1 + x ^ 2)⁻¹ := by
  have hM : ∀ x : ℝ, ‖f x‖ ≤ K := fun x => by nlinarith [hK x, norm_nonneg (f x), sq_nonneg x]
  have hS : ∀ x : ℝ, x ^ 2 * ‖f x‖ ≤ K := fun x => by nlinarith [hK x, norm_nonneg (f x), sq_nonneg x]
  have h1 := h.norm_le_decay hσ hM hS (x + y * I)
  have h2 : (x + y * I : ℂ).im = y := by simp
  have h3 : x ^ 2 ≤ ‖(x + y * I : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; nlinarith [sq_nonneg y]
  rw [h2] at h1
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (f (x + y * I))]

/-- Moving the line of integration. -/
lemma integral_shift {h : ℂ → ℂ} (hd : Differentiable ℂ h) (y B : ℝ)
    (hB : ∀ x t : ℝ, |t| ≤ |y| → ‖h (x + t * I)‖ ≤ B * (1 + x ^ 2)⁻¹) :
    ∫ x : ℝ, h x = ∫ x : ℝ, h (x + y * I) := by
  have hB0 : 0 ≤ B := by
    have := (norm_nonneg _).trans (hB 0 0 (by simp))
    simpa using this
  have hi : ∀ t : ℝ, |t| ≤ |y| → Integrable fun x : ℝ => h (x + t * I) := by
    intro t ht
    refine (integrable_inv_one_add_sq.const_mul B).mono' ?_ (Eventually.of_forall fun x => hB x t ht)
    exact (hd.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hi0 : Integrable fun x : ℝ => h x := by simpa using hi 0 (by simp)
  have t1 := intervalIntegral_tendsto_integral hi0 (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
  have t2 := intervalIntegral_tendsto_integral (hi y le_rfl) (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
  have t3 := t1.sub t2
  have hrect : ∀ R : ℝ, (∫ x : ℝ in (-R)..R, h x) - (∫ x : ℝ in (-R)..R, h (x + y * I)) =
      I • (∫ t : ℝ in (0 : ℝ)..y, h ((-R : ℝ) + t * I)) - I • (∫ t : ℝ in (0 : ℝ)..y, h ((R : ℝ) + t * I)) := by
    intro R
    have := integral_boundary_rect_eq_zero_of_differentiableOn h ((-R : ℝ) : ℂ) (R + y * I) hd.differentiableOn
    simp at this
    simp only [smul_eq_mul, Complex.ofReal_neg]
    linear_combination this
  have hv : ∀ R : ℝ, ∀ s : ℝ, s ^ 2 = R ^ 2 → ‖∫ t : ℝ in (0 : ℝ)..y, h ((s : ℝ) + t * I)‖ ≤ B * (1 + R ^ 2)⁻¹ * |y| := by
    intro R s hs
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y) (f := fun t : ℝ => h (s + t * I))
      (C := B * (1 + R ^ 2)⁻¹) ?_
    · simpa using this
    · intro t ht
      rw [← hs]
      refine hB s t ?_
      rcases Set.mem_uIoc.mp ht with h | h
      · rw [abs_of_pos h.1, abs_of_pos (h.1.trans_le h.2)]; exact h.2
      · rw [abs_of_nonpos h.2, abs_of_neg (h.1.trans_le h.2)]; linarith [h.1]
  have t4 : Tendsto (fun R : ℝ => 2 * (B * (1 + R ^ 2)⁻¹ * |y|)) atTop (𝓝 0) := by
    have : Tendsto (fun R : ℝ => (1 + R ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))
    have := ((this.const_mul B).mul_const |y|).const_mul 2
    simpa using this
  have t5 : Tendsto (fun R : ℝ => (∫ x : ℝ in (-R)..R, h x) - ∫ x : ℝ in (-R)..R, h (x + y * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun R => ?_) t4
    rw [hrect]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
    have := hv R (-R) (by ring)
    have := hv R R rfl
    linarith
  have := tendsto_nhds_unique t3 t5
  exact sub_eq_zero.mp this

lemma fourier_vanish_pos (hσ : 0 ≤ σ) (h : ExpTypeLE σ f) {K : ℝ} (hK : ∀ x : ℝ, (1 + x ^ 2) * ‖f x‖ ≤ K)
    {w : ℝ} (hw : σ < 2 * Real.pi * w) : 𝓕 (fun x : ℝ => f x) w = 0 := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hK0 : 0 ≤ K := by have := hK 0; simp at this; exact (norm_nonneg _).trans this
  set g : ℂ → ℂ := fun z => cexp (-2 * Real.pi * w * I * z) * f z with hg
  have hgd : Differentiable ℂ g := (by fun_prop : Differentiable ℂ fun z : ℂ => cexp (-2 * Real.pi * w * I * z)).mul h.diff
  have hgn : ∀ x y : ℝ, ‖g (x + y * I)‖ = Real.exp (2 * Real.pi * w * y) * ‖f (x + y * I)‖ := by
    intro x y
    rw [hg]; simp only [norm_mul, Complex.norm_exp]
    congr 2
    have : (-2 * Real.pi * w * I * (x + y * I) : ℂ) = ((2 * Real.pi * w * y : ℝ) : ℂ) + ((-2 * Real.pi * w * x : ℝ) : ℂ) * I := by
      push_cast
      linear_combination (-2 * Real.pi * w * y : ℂ) * I_sq
    rw [this]; simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  have hgb : ∀ x y : ℝ, ‖g (x + y * I)‖ ≤ 2 * K * Real.exp (σ * |y| + 2 * Real.pi * w * y) * (1 + x ^ 2)⁻¹ := by
    intro x y
    rw [hgn, Real.exp_add]
    have := mul_le_mul_of_nonneg_left (decay_plane hσ h hK x y) (Real.exp_pos (2 * Real.pi * w * y)).le
    refine this.trans (le_of_eq (by ring))
  have hw0 : 0 < 2 * Real.pi * w := hσ.trans_lt hw
  have e0 : (∫ v : ℝ, cexp (↑(-2 * Real.pi * v * w) * I) • f v) = ∫ v : ℝ, g v := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hg, smul_eq_mul]
    congr 2; push_cast; ring
  rw [e0]
  have key : ∀ T : ℝ, 0 ≤ T → ‖∫ v : ℝ, g v‖ ≤ 2 * K * Real.exp (-(2 * Real.pi * w - σ) * T) * ∫ x : ℝ, (1 + x ^ 2)⁻¹ := by
    intro T hT
    rw [integral_shift hgd (-T) (2 * K * Real.exp ((σ + 2 * Real.pi * w) * T)) ?_]
    · rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall fun x => ?_)
      refine (hgb x (-T)).trans (le_of_eq ?_)
      rw [abs_neg, abs_of_nonneg hT]
      congr 3; ring
    · intro x t ht
      rw [abs_neg, abs_of_nonneg hT] at ht
      refine (hgb x t).trans ?_
      have h1 : σ * |t| + 2 * Real.pi * w * t ≤ (σ + 2 * Real.pi * w) * T := by
        nlinarith [le_abs_self t, abs_nonneg t]
      gcongr
  have ht : Tendsto (fun T : ℝ => 2 * K * Real.exp (-(2 * Real.pi * w - σ) * T) * ∫ x : ℝ, (1 + x ^ 2)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => -(2 * Real.pi * w - σ) * T) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    have := ((Real.tendsto_exp_atBot.comp h1).const_mul (2 * K)).mul_const (∫ x : ℝ, (1 + x ^ 2)⁻¹)
    simpa using this
  have : ‖∫ v : ℝ, g v‖ ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT using key T hT
  exact norm_le_zero_iff.mp this

lemma integrable_of_decay (h : ExpTypeLE σ f) {K : ℝ} (hK : ∀ x : ℝ, (1 + x ^ 2) * ‖f x‖ ≤ K) :
    Integrable fun x : ℝ => f x := by
  refine (integrable_inv_one_add_sq.const_mul K).mono'
    (h.diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith [hK x]

/-- **Paley–Wiener, the direction used in the paper**, endpoints included: the Fourier integral of an entire function of
type at most `σ` with quadratic decay on the real line vanishes at `w` when `2π|w| ≥ σ`. -/
theorem fourier_vanish (hσ : 0 ≤ σ) (h : ExpTypeLE σ f) {K : ℝ} (hK : ∀ x : ℝ, (1 + x ^ 2) * ‖f x‖ ≤ K)
    {w : ℝ} (hw : σ ≤ 2 * Real.pi * |w|) : 𝓕 (fun x : ℝ => f x) w = 0 := by
  have hpos : ∀ {f : ℂ → ℂ}, ExpTypeLE σ f → (∀ x : ℝ, (1 + x ^ 2) * ‖f x‖ ≤ K) → ∀ w : ℝ, σ ≤ 2 * Real.pi * w →
      𝓕 (fun x : ℝ => f x) w = 0 := by
    intro f h hK w hw
    have hc : Continuous (𝓕 (fun x : ℝ => f x)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact continuous_inner) (integrable_of_decay h hK)
    have h1 : Tendsto (𝓕 (fun x : ℝ => f x)) (𝓝[>] w) (𝓝 (𝓕 (fun x : ℝ => f x) w)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine (tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)).trans rfl
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv' : w < v := hv
    exact (fourier_vanish_pos hσ h hK (by nlinarith [Real.pi_pos])).symm
  rcases le_total 0 w with h0 | h0
  · rw [abs_of_nonneg h0] at hw
    exact hpos h hK w hw
  · rw [abs_of_nonpos h0] at hw
    have hn : ExpTypeLE σ (fun z => f (-z)) := by
      refine ⟨h.diff.comp (by fun_prop), fun ε hε => ?_⟩
      obtain ⟨C, hC⟩ := h.growth ε hε
      exact ⟨C, fun z => by simpa using hC (-z)⟩
    have h2 := hpos hn (fun x => by have := hK (-x); simpa using this) (-w) hw
    rw [Real.fourier_real_eq_integral_exp_smul] at h2 ⊢
    rw [← h2, ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp

/-- An even function has an even Fourier integral. -/
lemma fourier_even (he : ∀ z, f (-z) = f z) (w : ℝ) :
    𝓕 (fun x : ℝ => f x) (-w) = 𝓕 (fun x : ℝ => f x) w := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp [he]

/-- **Periodization.** If `f` is even, entire, of type at most `2π(n + 1)`, with quadratic decay on the real line, then
`∑_l f(x + l)` is the trigonometric polynomial of degree at most `n` in `2πx` with a symmetric coefficient sequence `u`. -/
theorem periodize (n : ℕ) (h : ExpTypeLE σ f) (hσ : 0 ≤ σ) (hσn : σ ≤ 2 * Real.pi * (n + 1)) (he : ∀ z, f (-z) = f z)
    {K : ℝ} (hK : ∀ x : ℝ, (1 + x ^ 2) * ‖f x‖ ≤ K) :
    ∃ u : ℤ → ℝ, (∀ r : ℤ, n < r.natAbs → u r = 0) ∧ (∀ r : ℤ, u (-r) = u r) ∧
      ∀ x : ℝ, fourierTransformR n u (2 * Real.pi * x) = (∑' l : ℤ, f ((x : ℂ) + l)).re := by
  have hvan : ∀ m : ℤ, n < m.natAbs → 𝓕 (fun x : ℝ => f x) (m : ℝ) = 0 := by
    intro m hm
    refine fourier_vanish hσ h hK (hσn.trans ?_)
    have : (n : ℝ) + 1 ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hm
    have := Real.pi_pos
    gcongr
  refine ⟨fun r => (𝓕 (fun x : ℝ => f x) (r : ℝ)).re, fun r hr => by simp [hvan r hr], fun r => ?_, fun x => ?_⟩
  · have := fourier_even he (r : ℝ)
    simp only [Int.cast_neg, this]
  have hO : (fun x : ℝ => f x) =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound |K| ?_
    have : ∀ᶠ x : ℝ in cocompact ℝ, 1 ≤ ‖x‖ := (tendsto_norm_cocompact_atTop).eventually_ge_atTop 1
    filter_upwards [this] with x hx
    rw [Real.rpow_neg (abs_nonneg x), Real.norm_of_nonneg (by positivity), Real.rpow_two, sq_abs, ← div_eq_mul_inv]
    have hx0 : 0 < x ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]; positivity
    rw [le_div_iff₀ hx0]
    nlinarith [hK x, norm_nonneg (f x), le_abs_self K]
  have hcont : Continuous fun x : ℝ => f x := h.diff.continuous.comp Complex.continuous_ofReal
  have hsupp : ∀ m : ℤ, m ∉ Finset.Icc (-(n : ℤ)) n → 𝓕 (fun x : ℝ => f x) (m : ℝ) = 0 := by
    intro m hm
    apply hvan
    rw [Finset.mem_Icc] at hm
    omega
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hcont (b := 2) one_lt_two hO
    (summable_of_ne_finset_zero (s := Finset.Icc (-(n : ℤ)) n) hsupp) x
  have e1 : (∑' l : ℤ, f ((x : ℂ) + l)) = ∑' l : ℤ, (fun x : ℝ => f x) (x + l) := by
    refine tsum_congr fun l => ?_
    push_cast; rfl
  rw [e1, hpois, tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) n) (fun m hm => by rw [hsupp m hm, zero_mul]),
    SmoothProof.sum_Icc_neg_eq]
  have hexp : ∀ r : ℕ, (fourier (r : ℤ) (x : UnitAddCircle) + fourier (-(r : ℤ)) (x : UnitAddCircle) : ℂ) =
      ((2 * Real.cos (r * (2 * Real.pi * x)) : ℝ) : ℂ) := by
    intro r
    rw [fourier_coe_apply, fourier_coe_apply]
    push_cast
    rw [Complex.cos]
    have a1 : (2 * Real.pi * I * r * x / 1 : ℂ) = r * (2 * Real.pi * x) * I := by ring
    have a2 : (2 * Real.pi * I * -r * x / 1 : ℂ) = -(r * (2 * Real.pi * x)) * I := by ring
    rw [a1, a2]; ring
  unfold fourierTransformR
  rw [Complex.add_re, Complex.re_sum, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun r _ => ?_
    have := fourier_even he (r : ℝ)
    push_cast
    rw [this, ← mul_add]
    have h3 := hexp r
    push_cast at h3
    rw [h3]
    have h4 : (2 * Complex.cos (r * (2 * Real.pi * x)) : ℂ) = ((2 * Real.cos (r * (2 * Real.pi * x)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h4, Complex.re_mul_ofReal]
    ring

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.fourier_vanish
#print axioms DiscreteSmoothing.Limit.periodize
