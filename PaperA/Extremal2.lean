import PaperA.Extremal1

/-!
# Uniqueness of the extremal function from the stability of the finite problem
-/

open Complex Filter Topology Polynomial

namespace DiscreteSmoothing.Limit

/-- The transform of a kernel at `x/M` is its polynomial at `sin²(x/2M)`. -/
lemma transform_eq_poly (n : ℕ) (u : ℤ → ℝ) {M : ℝ} (hM : 0 < M) (x : ℝ) :
    fourierTransformR n u (M⁻¹ * x) = (SmoothProof.polyOfKernel n u).eval (Real.sin ((2 * M)⁻¹ * x) ^ 2) := by
  have h1 := SmoothProof.polyOfKernel_eval_half_sub_cos n u (M⁻¹ * x)
  have h2 : (1 - Real.cos (M⁻¹ * x)) / 2 = Real.sin ((2 * M)⁻¹ * x) ^ 2 := by
    have h3 : M⁻¹ * x = 2 * ((2 * M)⁻¹ * x) := by field_simp
    rw [h3, Real.cos_two_mul, Real.cos_sq']; ring
  rw [h2] at h1
  rw [h1]; rfl

lemma smoothed_tendsto {f : ℂ → ℂ} (hf : Continuous f) (x : ℝ) :
    Tendsto (fun δ : ℝ => (smoothed δ f x).re) (𝓝[>] 0) (𝓝 (f x).re) := by
  have hc : Continuous fun δ : ℝ => (smoothed δ f x).re := by
    unfold smoothed
    have h1 : Continuous fun δ : ℝ => f (((1 - δ : ℝ) : ℂ) * x) := hf.comp (by fun_prop)
    have h2 : Continuous fun δ : ℝ => sincC (((δ / 2 : ℝ) : ℂ) * x) := sincC_differentiable.continuous.comp (by fun_prop)
    exact Complex.continuous_re.comp (h1.mul (h2.pow 2))
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have e : (smoothed 0 f x).re = (f x).re := by simp [smoothed, sincC_zero]
  rwa [e] at h

/-- **The uniqueness argument.** Let `P k` be polynomials with constants `L k`, `(2M)^a L k → E` for `M = ψ k + 1`, such that
every competitor `R` of the class with weighted maximum at most `L'` satisfies `|R - P k| ≤ 2 (L'/L k - 1) C(x)` at
`sin²(x/2M)`. If `P k (sin²(x/2M)) → G(x)`, then `G` is the only function of the limit class with bound `E`. -/
theorem unique_of_stability {cls : KernelClass} {a E : ℝ} (ha : 0 < a) (hE : 0 < E) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    {P : ℕ → ℝ[X]} {L : ℕ → ℝ} (hL : Tendsto (fun k => (2 * ((ψ k : ℝ) + 1)) ^ a * L k) atTop (𝓝 E)) {C : ℝ → ℝ}
    (hstab : ∀ᶠ k in atTop, ∀ (R : ℝ[X]) (L' : ℝ), PolyBound (a / 2) (ψ k) R L' →
      (cls = .class2 → ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ R.eval t) → ∀ x : ℝ,
        |R.eval (Real.sin ((2 * ((ψ k : ℝ) + 1))⁻¹ * x) ^ 2) - (P k).eval (Real.sin ((2 * ((ψ k : ℝ) + 1))⁻¹ * x) ^ 2)| ≤
          2 * (L' / L k - 1) * C x)
    {G : ℝ → ℝ} (hG : ∀ x : ℝ, Tendsto (fun k => (P k).eval (Real.sin ((2 * ((ψ k : ℝ) + 1))⁻¹ * x) ^ 2)) atTop (𝓝 (G x)))
    {f : ℂ → ℂ} (hf : InLimitClass cls f) (hfE : ∀ x : ℝ, |x| ^ a * ‖f x‖ ≤ E) (x : ℝ) : (f x).re = G x := by
  have hMt : Tendsto (fun k => (ψ k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hψ)
  have hneg : ∀ b : ℝ, 0 < b → Tendsto (fun k => ((ψ k : ℝ) + 1) ^ (-b)) atTop (𝓝 0) := fun b hb =>
    (tendsto_rpow_neg_atTop hb).comp hMt
  have key : ∀ δ : ℝ, 0 < δ → δ < 1 → |(smoothed δ f x).re - G x| ≤ 2 * (((1 - δ) ^ a)⁻¹ - 1) * C x := by
    intro δ hδ0 hδ1
    have hd : 0 < 1 - δ := by linarith
    obtain ⟨B, hB0, hB⟩ := upper_kernel hf ha hfE hδ0 hδ1
    choose u hu1 hu2 hu3 hu4 hu5 hu6 using hB
    let p : ℕ → ℝ := fun k => fourierTransformR (ψ k) (u (ψ k)) 0
    let T : ℕ → ℝ := fun k => E / (1 - δ) ^ a + B * ((ψ k : ℝ) + 1) ^ (-(2 : ℝ))
    have hε := (hneg (a + 2) (by linarith)).const_mul B
    rw [mul_zero] at hε
    have hp : Tendsto p atTop (𝓝 1) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun k => hu5 (ψ k)) hε
    have hT : Tendsto T atTop (𝓝 (E / (1 - δ) ^ a + B * 0)) := tendsto_const_nhds.add ((hneg 2 two_pos).const_mul B)
    rw [mul_zero, add_zero] at hT
    -- the values of the competitors
    have hval : Tendsto (fun k => fourierTransformR (ψ k) (u (ψ k)) (((ψ k : ℝ) + 1)⁻¹ * x)) atTop (𝓝 (smoothed δ f x).re) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hε
      filter_upwards [hMt.eventually_ge_atTop |x|] with k hk
      have hM : (0 : ℝ) < (ψ k : ℝ) + 1 := by positivity
      have hπ := Real.pi_pos
      have h2 := hu6 (ψ k) (x / (2 * Real.pi * ((ψ k : ℝ) + 1))) (by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi * ((ψ k : ℝ) + 1)), div_le_iff₀ (by positivity)]
        have h3 := Real.two_le_pi
        nlinarith)
      have e1 : 2 * Real.pi * (x / (2 * Real.pi * ((ψ k : ℝ) + 1))) = ((ψ k : ℝ) + 1)⁻¹ * x := by field_simp
      have e2 : 2 * Real.pi * ((ψ k : ℝ) + 1) * (x / (2 * Real.pi * ((ψ k : ℝ) + 1))) = x := by field_simp
      rw [e1, e2] at h2
      exact h2
    have hlhs : Tendsto (fun k => |(p k)⁻¹ * fourierTransformR (ψ k) (u (ψ k)) (((ψ k : ℝ) + 1)⁻¹ * x) -
        (P k).eval (Real.sin ((2 * ((ψ k : ℝ) + 1))⁻¹ * x) ^ 2)|) atTop (𝓝 |(1 : ℝ)⁻¹ * (smoothed δ f x).re - G x|) :=
      (((hp.inv₀ one_ne_zero).mul hval).sub (hG x)).abs
    have hrhs : Tendsto (fun k => 2 * ((T k / p k) / ((2 * ((ψ k : ℝ) + 1)) ^ a * L k) - 1) * C x) atTop
        (𝓝 (2 * ((E / (1 - δ) ^ a / 1) / E - 1) * C x)) :=
      ((((hT.div hp one_ne_zero).div hL hE.ne').sub_const 1).const_mul 2).mul_const _
    have hfin := le_of_tendsto_of_tendsto hlhs hrhs ?_
    · rw [inv_one, one_mul, div_one] at hfin
      have e : E / (1 - δ) ^ a / E = ((1 - δ) ^ a)⁻¹ := by field_simp
      rwa [e] at hfin
    · filter_upwards [hstab, hp.eventually (lt_mem_nhds (show (0 : ℝ) < 1 from one_pos))] with k hk hpk
      set n := ψ k with hn
      set M : ℝ := (n : ℝ) + 1 with hM
      have hM0 : 0 < M := by positivity
      have hpk' : 0 < p k := hpk
      set K := SmoothProof.polyOfKernel n (u n) with hK
      have hK0 : K.eval 0 = p k := by
        have := transform_eq_poly n (u n) hM0 0
        simp only [mul_zero, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
        exact this.symm
      have hMa : 0 < M ^ a := by positivity
      have h2a : (0 : ℝ) < 2 ^ a := by positivity
      have hKb := (trigValue_le_iff n (u n)).mp (hu4 n)
      have h1 := hk (Polynomial.C (p k)⁻¹ * K) (T k / M ^ a / 2 ^ a / p k) ⟨?_, ?_, fun t ht => ?_⟩ (fun hc t ht => ?_) x
      · rw [eval_mul, eval_C, ← transform_eq_poly n (u n) hM0 x] at h1
        refine h1.trans (le_of_eq ?_)
        congr 3
        rw [Real.mul_rpow (by norm_num) hM0.le]
        field_simp
      · exact (natDegree_C_mul_le _ _).trans (SmoothProof.polyOfKernel_natDegree_le n (u n))
      · rw [eval_mul, eval_C, hK0, inv_mul_cancel₀ hpk'.ne']
      · rw [eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hpk'), le_div_iff₀ hpk']
        have h3 := hKb t ht
        calc _ = t ^ (a / 2) * |K.eval t| := by field_simp
          _ ≤ _ := h3
      · rw [eval_mul, eval_C]
        refine mul_nonneg (inv_pos.mpr hpk').le ?_
        have h3 : ∀ ξ : ℝ, 0 ≤ fourierTransformR n (u n) ξ := by simpa [hc] using hu3 n
        have h4 : Real.cos (Real.arccos (1 - 2 * t)) = 1 - 2 * t :=
          Real.cos_arccos (by linarith [ht.2]) (by linarith [ht.1])
        have h5 := SmoothProof.polyOfKernel_eval_half_sub_cos n (u n) (Real.arccos (1 - 2 * t))
        rw [h4, show (1 - (1 - 2 * t)) / 2 = t by ring] at h5
        rw [hK, h5]; exact h3 _
  -- `δ → 0`
  have h1 := ((smoothed_tendsto hf.class1.type.diff.continuous x).sub_const (G x)).abs
  have h2 : Tendsto (fun δ : ℝ => 2 * (((1 - δ) ^ a)⁻¹ - 1) * C x) (𝓝[>] 0) (𝓝 (2 * (((1 - (0 : ℝ)) ^ a)⁻¹ - 1) * C x)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine Tendsto.mul_const _ (Tendsto.const_mul _ (Tendsto.sub_const (Tendsto.inv₀ ?_ (by simp)) _))
    exact Tendsto.rpow_const ((continuous_const.sub continuous_id).tendsto 0) (Or.inr ha.le)
  rw [sub_zero, Real.one_rpow, inv_one, sub_self, mul_zero, zero_mul] at h2
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ using key δ hδ.1 hδ.2)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h3)

/-- Two entire functions that agree on the real line are equal. -/
lemma eq_of_real {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (h : ∀ x : ℝ, f x = g x) : f = g := by
  have h1 : AnalyticOnNhd ℂ f Set.univ := fun y _ => hf.analyticAt y
  have h2 : AnalyticOnNhd ℂ g Set.univ := fun y _ => hg.analyticAt y
  have h3 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
    have ht : Tendsto (fun m : ℕ => ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        rw [Complex.ofReal_zero] at this
        exact this
      · have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        exact Complex.ofReal_ne_zero.mpr this.ne'
    exact ht.frequently (Frequently.of_forall fun m => h _)
  funext z
  exact h1.eqOn_of_preconnected_of_frequently_eq h2 isPreconnected_univ (Set.mem_univ 0) h3 (Set.mem_univ z)

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.unique_of_stability
