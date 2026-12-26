import PaperA.Integer2
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Algebra.Polynomial.Reverse

/-!
# The phase near infinity (Paper A, Theorem 4.2(1))

Let `W` be a real monic polynomial of degree `k - 1`. For large `|z|` there is a single-valued odd function `T z = z + o(1)` with
`T'² W(z²) = z^{2k-2}`. If `E² - z^{2k} g² = D² W(z²)`, `D = k g + z g'`, then `Φ = z^k g` and `B = Φ'/T'` satisfy `Φ' = T' B` and
`B' = -T' Φ`, so `Φ = a cos T + b sin T` with constants `a`, `b`; by parity one of them is `0` (`exterior`).
-/

open Complex Filter Topology Metric Set Polynomial

namespace DiscreteSmoothing.Limit

/-- `W(z²)/z^{2q}` as a function of `ζ = 1/z`. -/
noncomputable def omg (W : ℝ[X]) (ζ : ℂ) : ℂ := evalC W.reverse (ζ ^ 2)

lemma omg_even (W : ℝ[X]) (ζ : ℂ) : omg W (-ζ) = omg W ζ := by unfold omg; rw [neg_sq]

lemma omg_diff (W : ℝ[X]) : Differentiable ℂ (omg W) := (evalC_differentiable W.reverse).comp (differentiable_pow 2)

lemma omg_zero {W : ℝ[X]} (hW : W.Monic) : omg W 0 = 1 := by
  have h := evalC_ofReal W.reverse 0
  unfold omg
  rw [zero_pow two_ne_zero]
  rw [Complex.ofReal_zero] at h
  rw [h, ← coeff_zero_eq_eval_zero, coeff_zero_reverse, hW.leadingCoeff, Complex.ofReal_one]

lemma omg_inv {W : ℝ[X]} {q : ℕ} (hd : W.natDegree = q) {z : ℂ} (hz : z ≠ 0) : z ^ (2 * q) * omg W z⁻¹ = evalC W (z ^ 2) := by
  letI : Invertible (z ^ 2) := invertibleOfNonzero (pow_ne_zero 2 hz)
  have h1 := eval₂_reverse_mul_pow (algebraMap ℝ ℂ) (z ^ 2) W
  rw [hd, invOf_eq_inv] at h1
  unfold omg evalC
  rw [aeval_def, aeval_def, inv_pow, pow_mul, mul_comm]
  exact h1

/-- The function `σ = ω^{-1/2}` near `0` and the correction `τ` of the phase. -/
lemma exists_phase {W : ℝ[X]} (hW : W.Monic) : ∃ (r : ℝ) (σ τ : ℂ → ℂ), 0 < r ∧ (∀ ζ ∈ ball (0 : ℂ) r, σ ζ ^ 2 * omg W ζ = 1) ∧
    (∀ ζ ∈ ball (0 : ℂ) r, σ (-ζ) = σ ζ) ∧ DifferentiableOn ℂ σ (ball 0 r) ∧ σ 0 = 1 ∧
    (∀ ζ ∈ ball (0 : ℂ) r, ∃ t, HasDerivAt τ t ζ ∧ 1 - ζ ^ 2 * t = σ ζ) ∧ (∀ ζ, τ (-ζ) = -τ ζ) ∧ τ 0 = 0 := by
  have h0 := omg_zero hW
  have hcont := (omg_diff W).continuous.tendsto 0
  rw [h0] at hcont
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane))
  have hslit : ∀ ζ ∈ ball (0 : ℂ) r, omg W ζ ∈ Complex.slitPlane := fun ζ hζ => hball (by simpa using hζ)
  let σ : ℂ → ℂ := fun ζ => Complex.exp (-(1 / 2) * Complex.log (omg W ζ))
  have hσd : DifferentiableOn ℂ σ (ball 0 r) := fun ζ hζ =>
    ((((omg_diff W ζ).clog (hslit ζ hζ)).const_mul _).cexp).differentiableWithinAt
  have hσ2 : ∀ ζ ∈ ball (0 : ℂ) r, σ ζ ^ 2 * omg W ζ = 1 := fun ζ hζ => by
    have hne : omg W ζ ≠ 0 := Complex.slitPlane_ne_zero (hslit ζ hζ)
    have h1 : σ ζ ^ 2 = (omg W ζ)⁻¹ := by
      simp only [σ]
      rw [← Complex.exp_nat_mul]
      have : ((2 : ℕ) : ℂ) * (-(1 / 2) * Complex.log (omg W ζ)) = -Complex.log (omg W ζ) := by push_cast; ring
      rw [this, Complex.exp_neg, Complex.exp_log hne]
    rw [h1, inv_mul_cancel₀ hne]
  have hσe : ∀ ζ, σ (-ζ) = σ ζ := fun ζ => by simp only [σ, omg_even]
  have hσ0 : σ 0 = 1 := by simp [σ, h0]
  have hmem : ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ hr
  -- `σ = 1 + ζ² χ`
  have hσ' : deriv σ 0 = 0 := by
    have h1 : deriv (fun ζ => σ (-ζ)) 0 = -deriv σ (-0) := deriv_comp_neg σ 0
    have h2 : (fun ζ => σ (-ζ)) = σ := funext hσe
    rw [h2, neg_zero] at h1
    have : (2 : ℂ) * deriv σ 0 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  let χ : ℂ → ℂ := dslope (dslope σ 0) 0
  have hχd : DifferentiableOn ℂ χ (ball 0 r) := (Complex.differentiableOn_dslope hmem).mpr ((Complex.differentiableOn_dslope hmem).mpr hσd)
  have hχ : ∀ ζ, σ ζ = 1 + ζ ^ 2 * χ ζ := by
    intro ζ
    by_cases hζ : ζ = 0
    · subst hζ; simp [hσ0]
    · simp only [χ]
      rw [dslope_of_ne _ hζ, slope_def_field, dslope_same, hσ', dslope_of_ne _ hζ, slope_def_field, hσ0]
      field_simp; ring
  have hχe : ∀ ζ, χ (-ζ) = χ ζ := by
    intro ζ
    by_cases hζ : ζ = 0
    · simp [hζ]
    · have h1 := hχ ζ
      have h2 := hχ (-ζ)
      rw [hσe, h1, neg_sq] at h2
      have h3 : ζ ^ 2 * (χ (-ζ) - χ ζ) = 0 := by linear_combination -h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hζ))
  obtain ⟨F, hF⟩ := hχd.isExactOn_ball
  refine ⟨r, σ, fun ζ => -(F ζ - F (-ζ)) / 2, hr, hσ2, fun ζ _ => hσe ζ, hσd, hσ0, fun ζ hζ => ?_, fun ζ => ?_, by simp⟩
  · refine ⟨-χ ζ, ?_, by rw [hχ ζ]; ring⟩
    have hζ' : -ζ ∈ ball (0 : ℂ) r := by simpa using hζ
    have h1 : HasDerivAt (fun ζ => F (-ζ)) (χ (-ζ) * -1) ζ := (hF (-ζ) hζ').comp ζ (hasDerivAt_neg ζ)
    refine (((hF ζ hζ).sub h1).neg.div_const 2).congr_deriv ?_
    rw [hχe]; ring
  · beta_reduce; rw [neg_neg]; ring

/-- The exterior of a disc is preconnected. -/
lemma exterior_preconnected {R : ℝ} (hR : 0 < R) : IsPreconnected {z : ℂ | R < ‖z‖} := by
  have h1 : {z : ℂ | R < ‖z‖} = Complex.exp '' {w : ℂ | Real.log R < w.re} := by
    ext z
    constructor
    · intro hz
      have hz' : R < ‖z‖ := hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (hR.trans hz')
      refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
      change Real.log R < (Complex.log z).re
      rw [Complex.log_re]; exact Real.log_lt_log hR hz'
    · rintro ⟨w, hw, rfl⟩
      change R < ‖Complex.exp w‖
      rw [Complex.norm_exp]
      exact (Real.log_lt_iff_lt_exp hR).mp hw
  rw [h1]
  exact (convex_halfSpace_re_gt (Real.log R)).isPreconnected.image _ Complex.continuous_exp.continuousOn

theorem exterior {k : ℕ} (hk : 1 ≤ k) {W : ℝ[X]} (hW : W.Monic) (hWd : W.natDegree = k - 1) {E : ℝ} (hE : 0 < E) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (heven : ∀ z, g (-z) = g z) (h1 : g 0 = 1)
    (hid : ∀ z : ℂ, (E : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2 = (k * g z + z * deriv g z) ^ 2 * evalC W (z ^ 2)) :
    ∃ (R : ℝ) (T σ : ℂ → ℂ), 0 < R ∧ (∀ z, R < ‖z‖ → ‖T z - z‖ ≤ 1 / 100) ∧ (∀ z, R < ‖z‖ → 1 / 2 ≤ ‖σ z‖ ∧ ‖σ z‖ ≤ 2) ∧
      ∃ a b : ℂ, ((∀ z : ℂ, R < ‖z‖ → z ^ k * g z = a * Complex.cos (T z) ∧
          z ^ (k - 1) * (k * g z + z * deriv g z) = σ z * (-(a * Complex.sin (T z)))) ∧ a ^ 2 = E ^ 2 ∨
        (∀ z : ℂ, R < ‖z‖ → z ^ k * g z = b * Complex.sin (T z) ∧
          z ^ (k - 1) * (k * g z + z * deriv g z) = σ z * (b * Complex.cos (T z))) ∧ b ^ 2 = E ^ 2) := by
  obtain ⟨r, σ, τ, hr, hσ2, hσe, hσd, hσ0, hτd, hτo, hτ0⟩ := exists_phase hW
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hWd ⊢
  have hσc : ContinuousAt σ 0 := (hσd.differentiableAt (ball_mem_nhds _ hr)).continuousAt
  have hτc : ContinuousAt τ 0 := by
    obtain ⟨t, ht, _⟩ := hτd 0 (mem_ball_self hr); exact ht.continuousAt
  have hev : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖τ ζ‖ ≤ 1 / 100 ∧ 1 / 2 ≤ ‖σ ζ‖ ∧ ‖σ ζ‖ ≤ 2 := by
    have e1 := hτc.norm.tendsto
    have e2 := hσc.norm.tendsto
    rw [hτ0, norm_zero] at e1
    rw [hσ0, norm_one] at e2
    filter_upwards [e1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 100), e2.eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1),
      e2.eventually_le_const (by norm_num : (1 : ℝ) < 2)] with ζ a b c
    exact ⟨a, b, c⟩
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set R : ℝ := (min r s)⁻¹ with hRdef
  have hm : 0 < min r s := lt_min hr hs
  have hR : 0 < R := inv_pos.mpr hm
  have hinv : ∀ z : ℂ, R < ‖z‖ → ‖z⁻¹‖ < min r s := fun z hz => by
    rw [norm_inv]; exact inv_lt_of_inv_lt₀ hm hz
  have hz0 : ∀ z : ℂ, R < ‖z‖ → z ≠ 0 := fun z hz => norm_pos_iff.mp (hR.trans hz)
  have hinr : ∀ z : ℂ, R < ‖z‖ → z⁻¹ ∈ ball (0 : ℂ) r := fun z hz => by simpa using (hinv z hz).trans_le (min_le_left r s)
  let T : ℂ → ℂ := fun z => z + τ z⁻¹
  have hTd : ∀ z : ℂ, R < ‖z‖ → HasDerivAt T (σ z⁻¹) z := by
    intro z hz
    obtain ⟨t, ht, ht2⟩ := hτd _ (hinr z hz)
    have e1 := (hasDerivAt_id z).add (HasDerivAt.comp z ht (hasDerivAt_inv (hz0 z hz)))
    refine e1.congr_deriv ?_
    rw [← ht2]; simp only [inv_pow]; ring
  have hTo : ∀ z, T (-z) = -T z := fun z => by simp only [T]; rw [inv_neg, hτo]; ring
  -- `D`, `Φ`, `B`
  set D : ℂ → ℂ := fun z => ((q + 1 : ℕ) : ℂ) * g z + z * deriv g z with hD
  have hDd : Differentiable ℂ D := (hg.const_mul _).add (differentiable_id.mul hg.deriv)
  have hode : ∀ z : ℂ, deriv D z * evalC W (z ^ 2) + z * D z * evalC (derivative W) (z ^ 2) = -(z ^ (2 * (q + 1) - 1) * g z) :=
    fun z => first_order_equation hk hg h1 hid z
  let Φ : ℂ → ℂ := fun z => z ^ (q + 1) * g z
  let B : ℂ → ℂ := fun z => z ^ q * D z * (σ z⁻¹)⁻¹
  have hσne : ∀ z : ℂ, R < ‖z‖ → σ z⁻¹ ≠ 0 := fun z hz h => by
    have := hσ2 _ (hinr z hz); rw [h] at this; simp at this
  have hΦd : ∀ z, HasDerivAt Φ (z ^ q * D z) z := fun z => by
    refine ((hasDerivAt_pow (q + 1) z).mul (hg z).hasDerivAt).congr_deriv ?_
    simp only [hD, Nat.add_sub_cancel]; push_cast; ring
  have hBd : ∀ z : ℂ, R < ‖z‖ → HasDerivAt B (-(σ z⁻¹ * Φ z)) z := by
    intro z hz
    have hzne := hz0 z hz
    have hσz := hσne z hz
    have hσda : DifferentiableAt ℂ (fun z : ℂ => (σ z⁻¹)⁻¹) z :=
      ((hσd.differentiableAt (isOpen_ball.mem_nhds (hinr z hz))).comp z (differentiableAt_inv hzne)).inv hσz
    set s' := deriv (fun z : ℂ => (σ z⁻¹)⁻¹) z with hs'
    have d1 : HasDerivAt (fun z : ℂ => (σ z⁻¹)⁻¹) s' z := hσda.hasDerivAt
    -- `s² z^{2q} = W(z²)`
    have key : ∀ v : ℂ, R < ‖v‖ → (σ v⁻¹)⁻¹ ^ 2 * v ^ (2 * q) = evalC W (v ^ 2) := fun v hv => by
      have e1 := hσ2 _ (hinr v hv)
      have e2 := omg_inv hWd (hz0 v hv)
      have e3 := hσne v hv
      rw [← e2, inv_pow, ← eq_inv_of_mul_eq_one_right e1, mul_comm]
    have d2 : HasDerivAt (fun v : ℂ => (σ v⁻¹)⁻¹ ^ 2 * v ^ (2 * q))
        ((((2 : ℕ) : ℂ) * (σ z⁻¹)⁻¹ ^ (2 - 1) * s') * z ^ (2 * q) + (σ z⁻¹)⁻¹ ^ 2 * (((2 * q : ℕ) : ℂ) * z ^ (2 * q - 1))) z :=
      (d1.pow 2).mul (hasDerivAt_pow (2 * q) z)
    have d3 : HasDerivAt (fun v : ℂ => evalC W (v ^ 2)) (evalC (derivative W) (z ^ 2) * (((2 : ℕ) : ℂ) * z ^ (2 - 1))) z := by
      have e1 : HasDerivAt (evalC W) (evalC (derivative W) (z ^ 2)) (z ^ 2) := W.hasDerivAt_aeval (z ^ 2)
      exact HasDerivAt.comp (h₂ := evalC W) (h := fun v : ℂ => v ^ 2) z e1 (hasDerivAt_pow 2 z)
    have hopen : ∀ᶠ v in 𝓝 z, R < ‖v‖ := continuous_norm.continuousAt.eventually_const_lt hz
    have d4 := d2.unique (d3.congr_of_eventuallyEq (hopen.mono fun v hv => key v hv))
    have d5 := ((hasDerivAt_pow q z).mul (hDd z).hasDerivAt).mul d1
    refine d5.congr_deriv ?_
    have hk1 := key z hz
    have ho := hode z
    set S := (σ z⁻¹)⁻¹ with hS
    have hS0 : S ≠ 0 := inv_ne_zero hσz
    have hσS : σ z⁻¹ = S⁻¹ := by rw [hS, inv_inv]
    rw [hσS]
    have e6 : (2 * (q + 1) - 1 : ℕ) = 2 * q + 1 := by omega
    rw [e6] at ho
    simp only [Pi.mul_apply, Nat.cast_ofNat, pow_one] at d4 ⊢
    have hzq : z ^ q ≠ 0 := pow_ne_zero q hzne
    have goal2 : S * ((q * z ^ (q - 1) * D z + z ^ q * deriv D z) * S + z ^ q * D z * s') = -Φ z := by
      have hz2q : z ^ (2 * q) = z ^ q * z ^ q := by rw [two_mul, pow_add]
      have hpq : (q : ℂ) * z ^ (q - 1) * z = q * z ^ q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · simp [h]
        · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel h]
      have hp2q : ((2 * q : ℕ) : ℂ) * z ^ (2 * q - 1) * z = 2 * q * (z ^ q * z ^ q) := by
        rcases Nat.eq_zero_or_pos q with h | h
        · simp [h]
        · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega), hz2q]; push_cast; ring
      rw [hz2q] at hk1 d4
      refine mul_left_cancel₀ (mul_ne_zero hzq hzne) ?_
      have e7 : z ^ (2 * q + 1) = z ^ q * z ^ q * z := by rw [pow_succ, hz2q]
      rw [e7] at ho
      have e8 : Φ z = z ^ q * z * g z := by simp only [Φ]; rw [pow_succ]
      rw [e8]
      -- twice the claim, to use `d4`
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      refine mul_left_cancel₀ h2 ?_
      linear_combination (2 * S ^ 2 * D z * z ^ q) * hpq + (z * D z) * d4 - (S ^ 2 * D z) * hp2q + 2 * z * ho + (2 * z * deriv D z) * hk1
    have : S * ((q * z ^ (q - 1) * D z + z ^ q * deriv D z) * S + z ^ q * D z * s') = S * (-(S⁻¹ * Φ z)) := by
      rw [goal2]; field_simp
    exact mul_left_cancel₀ hS0 this
  -- the constants
  have hcs : ∀ z : ℂ, R < ‖z‖ → HasDerivAt (fun z => Complex.cos (T z)) (-Complex.sin (T z) * σ z⁻¹) z ∧
      HasDerivAt (fun z => Complex.sin (T z)) (Complex.cos (T z) * σ z⁻¹) z := fun z hz =>
    ⟨(hTd z hz).ccos, (hTd z hz).csin⟩
  have hΦB : ∀ z : ℂ, R < ‖z‖ → z ^ q * D z = σ z⁻¹ * B z := fun z hz => by
    have := hσne z hz
    simp only [B]
    rw [mul_comm (σ z⁻¹), mul_assoc, inv_mul_cancel₀ this, mul_one]
  have hopenE : IsOpen {z : ℂ | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hconst : ∀ f : ℂ → ℂ, (∀ z : ℂ, R < ‖z‖ → HasDerivAt f 0 z) → ∃ c, ∀ z : ℂ, R < ‖z‖ → f z = c := by
    intro f hf
    obtain ⟨c, hc⟩ := hopenE.exists_is_const_of_deriv_eq_zero (exterior_preconnected hR)
      (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hf z hz).deriv)
    exact ⟨c, hc⟩
  obtain ⟨a, ha⟩ := hconst (fun z => Φ z * Complex.cos (T z) - B z * Complex.sin (T z)) fun z hz => by
    obtain ⟨c1, c2⟩ := hcs z hz
    refine (((hΦd z).mul c1).sub ((hBd z hz).mul c2)).congr_deriv ?_
    rw [hΦB z hz]; ring
  obtain ⟨b, hb⟩ := hconst (fun z => Φ z * Complex.sin (T z) + B z * Complex.cos (T z)) fun z hz => by
    obtain ⟨c1, c2⟩ := hcs z hz
    refine (((hΦd z).mul c2).add ((hBd z hz).mul c1)).congr_deriv ?_
    rw [hΦB z hz]; ring
  have hsol : ∀ z : ℂ, R < ‖z‖ → Φ z = a * Complex.cos (T z) + b * Complex.sin (T z) ∧ B z = b * Complex.cos (T z) - a * Complex.sin (T z) := by
    intro z hz
    have e1 := ha z hz
    have e2 := hb z hz
    have e3 := Complex.sin_sq_add_cos_sq (T z)
    constructor
    · linear_combination (Complex.cos (T z)) * e1 + Complex.sin (T z) * e2 - Φ z * e3
    · linear_combination (Complex.cos (T z)) * e2 - Complex.sin (T z) * e1 - B z * e3
  -- a point outside, and parity
  obtain ⟨z1, hz1⟩ : ∃ z1 : ℂ, R < ‖z1‖ := ⟨((R + 1 : ℝ) : ℂ), by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩
  have hz1' : R < ‖-z1‖ := by rwa [norm_neg]
  have hdeven : ∀ z, deriv g (-z) = -deriv g z := fun z => by
    have h2 : deriv (fun z => g (-z)) z = -deriv g (-z) := deriv_comp_neg g z
    have h3 : (fun z => g (-z)) = g := funext heven
    rw [h3] at h2; rw [h2, neg_neg]
  have hDe : D (-z1) = D z1 := by simp only [hD, heven, hdeven]; ring
  have hΦp : Φ (-z1) = (-1) ^ (q + 1) * Φ z1 := by simp only [Φ]; rw [heven, neg_pow]; ring
  have hBp : B (-z1) = (-1) ^ q * B z1 := by
    simp only [B]; rw [hDe, neg_pow, inv_neg, hσe _ (hinr z1 hz1)]; ring
  have ea := ha z1 hz1
  have ea' := ha (-z1) hz1'
  have eb := hb z1 hz1
  have eb' := hb (-z1) hz1'
  simp only [hTo, Complex.cos_neg, Complex.sin_neg, hΦp, hBp] at ea' eb'
  have hab : a ^ 2 + b ^ 2 = (E : ℂ) ^ 2 := by
    have e1 : Φ z1 ^ 2 + B z1 ^ 2 = (E : ℂ) ^ 2 := by
      have e2 := hid z1
      have e3 := hσ2 _ (hinr z1 hz1)
      have e4 := omg_inv hWd (hz0 z1 hz1)
      have e5 := hσne z1 hz1
      have e6 : B z1 ^ 2 = D z1 ^ 2 * evalC W (z1 ^ 2) := by
        simp only [B]; rw [← e4, mul_pow, inv_pow]
        have : (σ z1⁻¹ ^ 2)⁻¹ = omg W z1⁻¹ := (eq_inv_of_mul_eq_one_right e3).symm
        rw [this, mul_pow, pow_mul, ← pow_mul z1 q 2, mul_comm q 2, pow_mul]; ring
      have e7 : Φ z1 ^ 2 = z1 ^ (2 * (q + 1)) * g z1 ^ 2 := by simp only [Φ]; rw [mul_pow, ← pow_mul, mul_comm (q + 1) 2]
      rw [e6, e7]
      linear_combination -e2
    have e3 := Complex.sin_sq_add_cos_sq (T z1)
    rw [← ea, ← eb, ← e1]
    linear_combination (Φ z1 ^ 2 + B z1 ^ 2) * e3
  refine ⟨R, T, fun z => σ z⁻¹, hR, fun z hz => ?_, fun z hz => ?_, a, b, ?_⟩
  · have : T z - z = τ z⁻¹ := by simp only [T]; ring
    rw [this]
    exact (hball (by simpa using (hinv z hz).trans_le (min_le_right r s))).1
  · exact (hball (by simpa using (hinv z hz).trans_le (min_le_right r s))).2
  · rcases Nat.even_or_odd q with hq | hq
    · right
      have h2 : (-1 : ℂ) ^ q = 1 := hq.neg_one_pow
      rw [pow_succ, h2] at ea'
      have ha0 : a = 0 := by
        have : (2 : ℂ) * a = 0 := by linear_combination -ea - ea'
        exact (mul_eq_zero.mp this).resolve_left two_ne_zero
      refine ⟨fun z hz => ?_, by rw [← hab, ha0]; ring⟩
      obtain ⟨e1, e2⟩ := hsol z hz
      rw [ha0] at e1 e2
      refine ⟨by change Φ z = _; rw [e1]; ring, by rw [hΦB z hz, e2]; ring⟩
    · left
      have h2 : (-1 : ℂ) ^ q = -1 := hq.neg_one_pow
      rw [pow_succ, h2] at eb'
      have hb0 : b = 0 := by
        have : (2 : ℂ) * b = 0 := by linear_combination -eb - eb'
        exact (mul_eq_zero.mp this).resolve_left two_ne_zero
      refine ⟨fun z hz => ?_, by rw [← hab, hb0]; ring⟩
      obtain ⟨e1, e2⟩ := hsol z hz
      rw [hb0] at e1 e2
      refine ⟨by change Φ z = _; rw [e1]; ring, by rw [hΦB z hz, e2]; ring⟩

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.exterior
