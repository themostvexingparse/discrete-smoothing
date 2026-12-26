import PaperA.SelectionMain
import PaperA.Integer3
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The selection rule for integer orders (Theorem 4.2(1)), in the form of the paper
-/

open Complex Filter Topology Polynomial ComplexConjugate

namespace DiscreteSmoothing.Limit

/-- The phase `θ(x) = ∫_0^x u^{k-1}/√W(u²) du` near `0`: its derivative, its parity, and its sign. -/
lemma phase_near_zero {k : ℕ} (hk : 1 ≤ k) {W : ℝ[X]} (hW0 : 0 < W.eval 0) : ∃ δ : ℝ, 0 < δ ∧
    (∀ x : ℝ, |x| < δ → 0 < W.eval (x ^ 2)) ∧
    (∀ x : ℝ, |x| < δ → HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, u ^ (k - 1) / Real.sqrt (W.eval (u ^ 2)))
      (x ^ (k - 1) / Real.sqrt (W.eval (x ^ 2))) x) ∧
    (∀ x : ℝ, (∫ u in (0 : ℝ)..(-x), u ^ (k - 1) / Real.sqrt (W.eval (u ^ 2))) =
      (-1) ^ k * ∫ u in (0 : ℝ)..x, u ^ (k - 1) / Real.sqrt (W.eval (u ^ 2))) ∧
    (∀ x : ℝ, 0 < x → x < δ → 0 < Real.sin (∫ u in (0 : ℝ)..x, u ^ (k - 1) / Real.sqrt (W.eval (u ^ 2)))) := by
  have hWc : Continuous fun u : ℝ => W.eval (u ^ 2) := (SmoothProof.poly_continuous W).comp (continuous_pow 2)
  set c : ℝ := W.eval 0 / 2 with hc
  have hc0 : 0 < c := by positivity
  let f : ℝ → ℝ := fun u => u ^ (k - 1) / Real.sqrt (W.eval (u ^ 2))
  let fc : ℝ → ℝ := fun u => u ^ (k - 1) / Real.sqrt (max (W.eval (u ^ 2)) c)
  have hmax : ∀ u, 0 < max (W.eval (u ^ 2)) c := fun u => hc0.trans_le (le_max_right _ _)
  have hfc : Continuous fc := (continuous_pow _).div (Real.continuous_sqrt.comp (hWc.max continuous_const)) fun u =>
    (Real.sqrt_pos.mpr (hmax u)).ne'
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), c < W.eval (u ^ 2) := by
    refine hWc.continuousAt.eventually_const_lt ?_
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; rw [hc]; linarith
  obtain ⟨δ₁, hδ₁, hb⟩ := Metric.eventually_nhds_iff.mp hev
  have hWb : ∀ u : ℝ, |u| < δ₁ → c < W.eval (u ^ 2) := fun u hu => hb (by simpa using hu)
  have hff : ∀ u : ℝ, |u| < δ₁ → f u = fc u := fun u hu => by simp only [f, fc]; rw [max_eq_left (hWb u hu).le]
  have hint : ∀ x : ℝ, |x| < δ₁ → (∫ u in (0 : ℝ)..x, f u) = ∫ u in (0 : ℝ)..x, fc u := fun x hx => by
    refine intervalIntegral.integral_congr fun u hu => hff u ?_
    have h1 : |u| ≤ |x| := by
      have := Set.abs_sub_left_of_mem_uIcc hu
      simpa using this
    exact lt_of_le_of_lt h1 hx
  have hder : ∀ x : ℝ, |x| < δ₁ → HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, f u) (f x) x := fun x hx => by
    have h1 : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, fc u) (fc x) x := (hfc.integral_hasStrictDerivAt 0 x).hasDerivAt
    rw [hff x hx]
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ y in 𝓝 x, |y| < δ₁ := continuous_abs.continuousAt.eventually_lt_const hx
    exact h2.mono hint
  have hpos : ∀ x : ℝ, 0 < x → x < δ₁ → 0 < ∫ u in (0 : ℝ)..x, f u := fun x hx hx1 => by
    rw [hint x (by rwa [abs_of_pos hx])]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hfc.intervalIntegrable _ _)
      (fun u hu => div_pos (pow_pos hu.1 _) (Real.sqrt_pos.mpr (hmax u))) hx
  have hθ0 : Tendsto (fun x => ∫ u in (0 : ℝ)..x, f u) (𝓝 0) (𝓝 0) := by
    have := (hder 0 (by simpa using hδ₁)).continuousAt.tendsto
    simpa using this
  obtain ⟨δ₂, hδ₂, hb2⟩ := Metric.eventually_nhds_iff.mp (hθ0.eventually_lt_const Real.pi_pos)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx => hc0.trans (hWb x (hx.trans_le (min_le_left _ _))),
    fun x hx => hder x (hx.trans_le (min_le_left _ _)), fun x => ?_, fun x hx hx1 => ?_⟩
  · have h1 : (∫ u in (0 : ℝ)..(-x), f u) = -∫ u in (0 : ℝ)..x, f (-u) := by
      rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm]
    have h2 : (fun u => f (-u)) = fun u => (-1 : ℝ) ^ (k - 1) * f u := by
      funext u; simp only [f]; rw [neg_sq, neg_pow]; ring
    have h3 : (-1 : ℝ) ^ k = (-1) ^ (k - 1) * (-1) := by rw [← pow_succ, Nat.sub_add_cancel hk]
    change (∫ u in (0 : ℝ)..(-x), f u) = _ * ∫ u in (0 : ℝ)..x, f u
    rw [h1, h2, intervalIntegral.integral_const_mul, h3]; ring
  · exact Real.sin_pos_of_pos_of_lt_pi (hpos x hx (hx1.trans_le (min_le_left _ _)))
      (hb2 (by simpa [abs_of_pos hx] using hx1.trans_le (min_le_right _ _)))

/-- **Theorem 4.2(1), the selection rule.** Let `W` be a real monic polynomial of degree `k - 1` with `W(0) > 0`. Assume that
`Φ = k √W(0) sin θ`, `θ(x) = ∫_0^x u^{k-1}/√W(u²) du`, which is defined for real `x` near `0`, continues to an entire function of the
form `x^k g`, and that `g` has only real zeros. Then `g` is the extremal function `g_k` (the only one, by `extremal_class1`),
`E₁(k) = k √W(0)`, and `W` is the polynomial of the identity (4.2) (unique by `integer_order`). -/
theorem selection_rule {k : ℕ} (hk : 1 ≤ k) {W : ℝ[X]} (hW : W.Monic) (hWd : W.natDegree = k - 1) (hW0 : 0 < W.eval 0) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g)
    (hΦ : ∀ᶠ x : ℝ in 𝓝 0, (x : ℂ) ^ k * g x =
      ((k * Real.sqrt (W.eval 0) * Real.sin (∫ u in (0 : ℝ)..x, u ^ (k - 1) / Real.sqrt (W.eval (u ^ 2))) : ℝ) : ℂ))
    (hreal : ∀ z, g z = 0 → z.im = 0) :
    IsExtremal k .class1 g ∧ limitConst k .class1 = k * Real.sqrt (W.eval 0) ∧
      ∀ z : ℂ, (limitConst k .class1 : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2 = (k * g z + z * deriv g z) ^ 2 * evalC W (z ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨δ₁, hδ₁, hWp, hθd, hθo, hθs⟩ := phase_near_zero hk hW0
  obtain ⟨δ₂, hδ₂, hb⟩ := Metric.eventually_nhds_iff.mp hΦ
  set θ : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, u ^ (k - 1) / Real.sqrt (W.eval (u ^ 2)) with hθ
  set E : ℝ := k * Real.sqrt (W.eval 0) with hE
  have hE0 : 0 < E := mul_pos hk0 (Real.sqrt_pos.mpr hW0)
  set δ := min δ₁ δ₂ with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
  have hf : ∀ x : ℝ, |x| < δ → (x : ℂ) ^ k * g x = ((E * Real.sin (θ x) : ℝ) : ℂ) := fun x hx =>
    hb (by simpa using hx.trans_le (min_le_right _ _))
  -- real on the real line
  have hgreal : ∀ z, conj (g (conj z)) = g z := by
    have h1 : (conj ∘ g ∘ conj : ℂ → ℂ) = g := by
      refine eq_of_pos (fun z => (hg (conj z)).conj_conj |> fun h => by simpa using h) hg hδ0 fun x hx hx1 => ?_
      have h2 := hf x (by rwa [abs_of_pos hx])
      have hx0 : (x : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hx.ne')
      have h3 : g x = (((E * Real.sin (θ x)) / x ^ k : ℝ) : ℂ) := by
        push_cast
        rw [eq_div_iff hx0, mul_comm, h2]; push_cast; ring
      simp only [Function.comp, Complex.conj_ofReal]
      rw [h3, Complex.conj_ofReal]
    exact fun z => congrFun h1 z
  have him : ∀ x : ℝ, (g x).im = 0 := fun x => by
    have h1 := hgreal x
    rw [Complex.conj_ofReal] at h1
    exact Complex.conj_eq_iff_im.mp h1
  have hgr : ∀ x : ℝ, g x = (((g x).re : ℝ) : ℂ) := fun x => by apply Complex.ext <;> simp [him x]
  have hfr : ∀ x : ℝ, |x| < δ → x ^ k * (g x).re = E * Real.sin (θ x) := fun x hx => by
    have h1 := hf x hx
    rw [hgr x] at h1
    exact_mod_cast h1
  -- even
  have heven : ∀ z, g (-z) = g z := by
    have h1 : (fun z => g (-z)) = g := by
      refine eq_of_pos (hg.comp differentiable_neg) hg hδ0 fun x hx hx1 => ?_
      have hx' : |x| < δ := by rwa [abs_of_pos hx]
      have h2 := hfr x hx'
      have h3 := hfr (-x) (by rwa [abs_neg])
      have h4 : Real.sin (θ (-x)) = (-1) ^ k * Real.sin (θ x) := by
        have h5 : θ (-x) = (-1) ^ k * θ x := hθo x
        rw [h5]
        rcases Nat.even_or_odd k with h | h
        · rw [h.neg_one_pow]; ring_nf
        · rw [h.neg_one_pow, neg_one_mul, Real.sin_neg]; ring
      rw [h4, neg_pow] at h3
      have h6 : (g ((-x : ℝ) : ℂ)).re = (g x).re := by
        have h7 : ((-1 : ℝ) ^ k * x ^ k) ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hx.ne')
        refine mul_left_cancel₀ h7 ?_
        rw [h3]; linear_combination (-(-1 : ℝ) ^ k) * h2
      rw [← Complex.ofReal_neg, hgr (-x), hgr x, h6]
    exact fun z => congrFun h1 z
  -- the identity
  let D : ℂ → ℂ := fun z => k * g z + z * deriv g z
  have hDd : Differentiable ℂ D := (hg.const_mul _).add (differentiable_id.mul hg.deriv)
  have hDr : ∀ x : ℝ, D x = (((D x).re : ℝ) : ℂ) := fun x => by
    apply Complex.ext
    · simp
    · simp [D, him x, deriv_im_zero hg him x]
  have hid : ∀ z : ℂ, (E : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2 = D z ^ 2 * evalC W (z ^ 2) := by
    have h1 : (fun z : ℂ => (E : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2) = fun z => D z ^ 2 * evalC W (z ^ 2) := by
      refine eq_of_pos (((differentiable_const _).sub ((differentiable_pow _).mul (hg.pow 2)))) ((hDd.pow 2).mul
        ((evalC_differentiable W).comp (differentiable_pow 2))) hδ0 fun x hx hx1 => ?_
      have hx' : |x| < δ := by rwa [abs_of_pos hx]
      have hx1' : |x| < δ₁ := hx'.trans_le (min_le_left _ _)
      have hWx := hWp x hx1'
      have hs := Real.sqrt_pos.mpr hWx
      have d1 : HasDerivAt (fun x : ℝ => x ^ k * (g x).re) (x ^ (k - 1) * (D x).re) x := by
        have e1 : HasDerivAt (fun y : ℝ => (g y).re) (deriv g x).re x := (hg x).hasDerivAt.real_of_complex
        refine ((hasDerivAt_pow k x).mul e1).congr_deriv ?_
        have e2 : (D x).re = k * (g x).re + x * (deriv g x).re := by simp [D, him x]
        have e3 : x ^ k = x ^ (k - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [e2, e3]; ring
      have d2 : HasDerivAt (fun x : ℝ => E * Real.sin (θ x)) (E * (Real.cos (θ x) * (x ^ (k - 1) / Real.sqrt (W.eval (x ^ 2))))) x :=
        ((hθd x hx1').sin).const_mul E
      have hnear : ∀ᶠ y : ℝ in 𝓝 x, |y| < δ := continuous_abs.continuousAt.eventually_lt_const hx'
      have d3 := d1.unique (d2.congr_of_eventuallyEq (hnear.mono hfr))
      have hxk : x ^ (k - 1) ≠ 0 := pow_ne_zero _ hx.ne'
      have h2 : (D x).re * Real.sqrt (W.eval (x ^ 2)) = E * Real.cos (θ x) := by
        refine mul_left_cancel₀ hxk ?_
        rw [← mul_assoc, d3]; field_simp
      have h3 := hfr x hx'
      have h4 : E ^ 2 - (x ^ k * (g x).re) ^ 2 = (D x).re ^ 2 * W.eval (x ^ 2) := by
        have e1 : (D x).re ^ 2 * W.eval (x ^ 2) = ((D x).re * Real.sqrt (W.eval (x ^ 2))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hWx.le]
        rw [e1, h2, h3]
        linear_combination (-(E ^ 2)) * Real.sin_sq_add_cos_sq (θ x)
      beta_reduce
      rw [← Complex.ofReal_pow x 2, evalC_ofReal, hDr x, hgr x]
      have h5 : ((E ^ 2 - (x ^ k * (g x).re) ^ 2 : ℝ) : ℂ) = (((D x).re ^ 2 * W.eval (x ^ 2) : ℝ) : ℂ) := by rw [h4]
      push_cast at h5
      rw [← h5, mul_pow, ← pow_mul, mul_comm k 2]
    exact fun z => congrFun h1 z
  -- `g(0) = 1`
  have hone : g 0 = 1 := by
    have h1 := hid 0
    have hD0 : D 0 = k * g 0 := by simp [D]
    have h2 := evalC_ofReal W 0
    rw [Complex.ofReal_zero] at h2
    have h20 : (2 * k) ≠ 0 := by omega
    rw [hD0, zero_pow h20, zero_mul, sub_zero, zero_pow two_ne_zero, h2] at h1
    have h0 := hgr 0
    rw [Complex.ofReal_zero] at h0
    set γ := (g 0).re with hγ
    rw [h0] at h1
    have h3 : E ^ 2 = (k * γ) ^ 2 * W.eval 0 := by exact_mod_cast h1
    have h4 : γ ^ 2 = 1 := by
      have h5 : E ^ 2 = (k : ℝ) ^ 2 * W.eval 0 := by rw [hE, mul_pow, Real.sq_sqrt hW0.le]
      have h6 : (k : ℝ) ^ 2 * W.eval 0 ≠ 0 := by positivity
      refine mul_left_cancel₀ h6 ?_
      linear_combination h5 - h3
    have h7 : 0 ≤ γ := by
      have h8 : Tendsto (fun x : ℝ => (g x).re) (𝓝[>] 0) (𝓝 γ) := by
        have h9 : Continuous fun x : ℝ => (g x).re := Complex.continuous_re.comp (hg.continuous.comp Complex.continuous_ofReal)
        have := h9.tendsto 0
        rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto h8 ?_
      have h10 : ∀ᶠ x : ℝ in 𝓝[>] 0, x < δ := nhdsWithin_le_nhds (eventually_lt_nhds hδ0)
      filter_upwards [self_mem_nhdsWithin, h10] with x hx hx1
      have hx0 : (0 : ℝ) < x := hx
      have h11 := hfr x (by rwa [abs_of_pos hx0])
      have h12 : 0 < x ^ k * (g x).re := by rw [h11]; exact mul_pos hE0 (hθs x hx0 (hx1.trans_le (min_le_left _ _)))
      exact (pos_of_mul_pos_right h12 (by positivity)).le
    have h13 : γ = 1 := by nlinarith
    rw [h0, h13, Complex.ofReal_one]
  have hsol : Sol k E W g := ⟨hk, hW, hWd, hE0, hg, heven, hone, him, hid⟩
  obtain ⟨h1, h2⟩ := hsol.selection_core hreal
  exact ⟨h1, h2.symm, by rw [← h2]; exact hid⟩

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.selection_rule
