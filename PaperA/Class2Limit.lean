import PaperA.Extremal6
import PaperA.Integer2

/-!
# Convergence of the finite extremal functions in the second class

`class2_tlu`: for any widths `n_k → ∞`, the extremal polynomials of the second class converge, in the variable `x`, to
`g_{a/2}(x/2)²`. `values_general` gives the values at the points `z²/N²`.
-/

open Complex Filter Topology Polynomial

namespace DiscreteSmoothing.Limit

theorem class2_tlu {a : ℝ} (ha : 0 < a) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {P : ℕ → ℝ[X]} {L : ℕ → ℝ}
    (hP : ∀ k, PolyBound (a / 2) (n k) (P k) (L k)) (hpos : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (P k).eval t)
    (hL : ∀ k, 2 ^ a * L k = finiteConst a (n k) .class2) {g : ℂ → ℂ} (hg : IsExtremal (a / 2) .class1 g) :
    (∃ B : ℝ, ∀ k, ∀ x : ℝ, ‖gfun (P k) ((n k : ℝ) + 1) x‖ ≤ B) ∧
      TendstoLocallyUniformly (fun k => gfun (P k) ((n k : ℝ) + 1)) (fun z => g ((2⁻¹ : ℝ) * z) ^ 2) atTop := by
  have hM0 : ∀ k, (0 : ℝ) < (n k : ℝ) + 1 := fun k => by positivity
  have hS : Tendsto (fun k => (2 * ((n k : ℝ) + 1)) ^ a * L k) atTop (𝓝 (limitConst a .class2)) := by
    refine ((limit_shift ha .class2).comp hn).congr fun k => ?_
    simp only [Function.comp]
    rw [← hL, Real.mul_rpow (by norm_num) (hM0 k).le]; ring
  obtain ⟨S, hSb⟩ := hS.bddAbove_range
  have hB : ∀ k, ∀ x : ℝ, ‖gfun (P k) ((n k : ℝ) + 1) x‖ ≤ bigB a S := fun k =>
    gfun_bounded ha (by linarith [Nat.cast_nonneg (α := ℝ) (n k)]) (by linarith) (hP k) (hSb ⟨k, rfl⟩)
  have htype : ∀ k, ExpTypeLE 1 (gfun (P k) ((n k : ℝ) + 1)) := fun k => gfun_type (hP k).deg (hM0 k) (by linarith)
  obtain ⟨hG, huniq⟩ := extremal_class2 ha hg
  refine ⟨⟨_, hB⟩, tlu_of_subseq (fun k => (htype k).diff.continuous) hG.1.1.type.diff.continuous fun ψ hψ => ?_⟩
  obtain ⟨G, φ, hφ, hGt, _, hlim⟩ := montel (fun k => gfun (P (ψ k)) ((n (ψ k) : ℝ) + 1)) (fun k => htype _) (fun k => hB _)
  have hpt : ∀ z, Tendsto (fun k => gfun (P (ψ (φ k))) ((n (ψ (φ k)) : ℝ) + 1) z) atTop (𝓝 (G z)) := fun z =>
    (tendstoLocallyUniformlyOn_univ.mpr hlim).tendsto_at (Set.mem_univ z)
  have hsub := hψ.comp hφ.tendsto_atTop
  have hMt : Tendsto (fun k => (n (ψ (φ k)) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp (hn.comp hsub))
  have hGc : LimitClass1 G := by
    refine ⟨hGt, fun z => ?_, fun x => ?_, ?_⟩
    · refine tendsto_nhds_unique (hpt (-z)) ((hpt z).congr fun k => ?_)
      rw [gfun_neg]
    · have h1 := (Complex.continuous_im.tendsto _).comp (hpt x)
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => ?_)
      simp only [Function.comp, gfun_ofReal, Complex.ofReal_im]
    · refine tendsto_nhds_unique (hpt 0) (tendsto_const_nhds.congr fun k => ?_)
      rw [gfun_zero _ _ (hP _).one]
  have hGE : IsExtremal a .class2 G := by
    refine ⟨⟨hGc, fun x => ?_⟩, fun x => ?_⟩
    · have h1 := (Complex.continuous_re.tendsto _).comp (hpt x)
      refine ge_of_tendsto' h1 fun k => ?_
      simp only [Function.comp, gfun_ofReal, Complex.ofReal_re]
      exact hpos _ _ (sin_sq_mem _)
    · have h1 := ((scaled_sin_tendsto hMt (tendsto_const_nhds (x := x))).abs.rpow_const (p := a) (Or.inr ha.le)).mul (hpt x).norm
      exact le_of_tendsto_of_tendsto' h1 (hS.comp hsub) fun k => gfun_weight (by positivity) (hP _) x
  rw [huniq G hGE] at hlim
  exact ⟨φ, hlim⟩

/-- The values of the finite functions at `z²/N²`, for general scales. -/
lemma values_general {b : ℝ} {P : ℕ → ℝ[X]} {M N : ℕ → ℝ} {G : ℂ → ℂ} (hMp : ∀ n, 0 < M n) (hMt : Tendsto M atTop atTop)
    (hN : Tendsto N atTop atTop) (hgn : ∀ n, Differentiable ℂ (gfun (P n) (M n))) (hgd : Differentiable ℂ G)
    (hlim : TendstoLocallyUniformly (fun n => gfun (P n) (M n)) G atTop) {z x₀ : ℝ}
    (hx : Tendsto (fun n => 2 * M n * Real.arcsin (z / N n)) atTop (𝓝 x₀)) :
    Tendsto (fun n : ℕ => (P n).eval ((N n ^ 2)⁻¹ * z ^ 2)) atTop (𝓝 (G x₀).re) ∧
    Tendsto (fun n : ℕ => 2 * (critPoly (b / 2) (P n)).eval ((N n ^ 2)⁻¹ * z ^ 2)) atTop (𝓝 (b * G x₀ + x₀ * deriv G x₀).re) := by
  let x : ℕ → ℝ := fun n => 2 * M n * Real.arcsin (z / N n)
  have hxc : Tendsto (fun n => (x n : ℂ)) atTop (𝓝 (x₀ : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hx
  have hsin : ∀ᶠ n : ℕ in atTop, Real.sin ((2 * M n)⁻¹ * x n) = z / N n := by
    filter_upwards [hN.eventually_gt_atTop |z|] with n hn
    have hN0 : 0 < N n := (abs_nonneg z).trans_lt hn
    have hz : |z / N n| < 1 := by rw [abs_div, abs_of_pos hN0, div_lt_one hN0]; exact hn
    have hz' := abs_lt.mp hz
    simp only [x]
    rw [inv_mul_cancel_left₀ (by have := hMp n; positivity), Real.sin_arcsin hz'.1.le hz'.2.le]
  have hsq : ∀ n : ℕ, (z / N n) ^ 2 = (N n ^ 2)⁻¹ * z ^ 2 := fun n => by rw [div_pow]; ring
  have h1 : Tendsto (fun n => gfun (P n) (M n) (x n : ℂ)) atTop (𝓝 (G x₀)) :=
    hlim.tendsto_comp hgd.continuous.continuousAt hxc
  have hder : TendstoLocallyUniformly (fun n : ℕ => deriv (gfun (P n) (M n))) (deriv G) atTop :=
    tendstoLocallyUniformlyOn_univ.mp ((tendstoLocallyUniformlyOn_univ.mpr hlim).deriv
      (Eventually.of_forall fun n => (hgn n).differentiableOn) isOpen_univ)
  have h2 : Tendsto (fun n => deriv (gfun (P n) (M n)) (x n : ℂ)) atTop (𝓝 (deriv G x₀)) :=
    hder.tendsto_comp hgd.deriv.continuous.continuousAt hxc
  have h3 := (cos_scaled_tlu hMt).tendsto_comp (continuous_const.continuousAt) hxc
  have h4 := (sin_scaled_tlu hMt).tendsto_comp (continuous_id.continuousAt) hxc
  constructor
  · refine ((Complex.continuous_re.tendsto _).comp h1).congr' ?_
    filter_upwards [hsin] with n hn
    simp only [Function.comp, gfun_ofReal, Complex.ofReal_re, hn, hsq]
  · have h5 := (((h3.const_mul (b : ℂ)).mul h1).add (h4.mul h2)).div h3 one_ne_zero
    rw [mul_one, div_one] at h5
    have h6 := (Complex.continuous_re.tendsto _).comp h5
    refine h6.congr' ?_
    have h7 := h3.eventually_ne one_ne_zero
    filter_upwards [hsin, h7] with n hn hc
    simp only [Function.comp, Pi.div_apply]
    rw [crit_identity b (P n) (hMp n), mul_div_cancel_left₀ _ hc, ← Complex.ofReal_mul, ← Complex.ofReal_sin, hn,
      ← Complex.ofReal_pow, evalC_ofReal, hsq]
    have : (2 * (((critPoly (b / 2) (P n)).eval ((N n ^ 2)⁻¹ * z ^ 2) : ℝ) : ℂ)) =
        ((2 * (critPoly (b / 2) (P n)).eval ((N n ^ 2)⁻¹ * z ^ 2) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.class2_tlu
#print axioms DiscreteSmoothing.Limit.values_general
