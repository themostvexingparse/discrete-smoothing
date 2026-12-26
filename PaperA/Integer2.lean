import PaperA.Integer1
import PaperA.Extremal6
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Integer order: the polynomial `W` (Theorem 4.2, existence, degree, formula (4.3)) and Lemma 5.3
-/

open Complex Filter Topology Polynomial

namespace DiscreteSmoothing.Limit

/-- Two entire functions that agree on an interval `(0, δ)` of the real line are equal. -/
lemma eq_of_pos {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x : ℝ, 0 < x → x < δ → f x = g x) : f = g := by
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
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with m hm
    exact h _ (by positivity) hm
  funext z
  exact h1.eqOn_of_preconnected_of_frequently_eq h2 isPreconnected_univ (Set.mem_univ 0) h3 (Set.mem_univ z)

/-- `2(n+1) arcsin(z/N) → z` for `N = 2n + k`. -/
lemma arcsin_scaled (k : ℕ) (z : ℝ) :
    Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1) * Real.arcsin (z / (2 * n + k))) atTop (𝓝 z) := by
  have hN : Tendsto (fun n : ℕ => (2 * n + k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have h1 : Tendsto (fun n : ℕ => z / (2 * n + k : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hN
  have h2 : Tendsto (fun n : ℕ => Real.arcsin (z / (2 * n + k))) atTop (𝓝 0) := by
    have := (Real.continuous_arcsin.tendsto 0).comp h1
    rwa [Real.arcsin_zero] at this
  have h3 : Tendsto (fun n : ℕ => (Real.sinc (Real.arcsin (z / (2 * n + k))))⁻¹) atTop (𝓝 1) := by
    have := ((Real.continuous_sinc.tendsto 0).comp h2).inv₀ (by simp)
    rwa [Real.sinc_zero, inv_one] at this
  have h4 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1) / (2 * n + k)) atTop (𝓝 1) := by
    have h5 : Tendsto (fun n : ℕ => 1 + (2 - (k : ℝ)) / (2 * n + k)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hN)
    rw [add_zero] at h5
    refine h5.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    field_simp; ring
  have h5 := (h4.mul_const z).mul h3
  rw [one_mul, mul_one] at h5
  refine h5.congr' ?_
  filter_upwards [hN.eventually_gt_atTop |z|] with n hn
  have hN0 : (0 : ℝ) < 2 * n + k := (abs_nonneg z).trans_lt hn
  have hz : |z / (2 * n + k)| < 1 := by rw [abs_div, abs_of_pos hN0, div_lt_one hN0]; exact hn
  have hz' := abs_lt.mp hz
  rcases eq_or_ne z 0 with h0 | h0
  · simp [h0]
  · have h6 : Real.arcsin (z / (2 * n + k)) ≠ 0 := by
      rw [Ne, Real.arcsin_eq_zero_iff]; exact div_ne_zero h0 hN0.ne'
    rw [Real.sinc_of_ne_zero h6, Real.sin_arcsin hz'.1.le hz'.2.le]
    field_simp

/-- The values of the finite functions at `z²/N²`. -/
lemma values_limit {k : ℕ} (hk : 1 ≤ k) {g : ℂ → ℂ} (hg : IsExtremal k .class1 g) {P : ℕ → ℝ[X]}
    (hP : ∀ n, IsPolyMin ((k : ℝ) / 2) n (P n)) (z : ℝ) :
    Tendsto (fun n : ℕ => (P n).eval (((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2)) atTop (𝓝 (g z).re) ∧
    Tendsto (fun n : ℕ => 2 * (critPoly ((k : ℝ) / 2) (P n)).eval (((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2)) atTop
      (𝓝 (k * g z + z * deriv g z).re) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨g₀, _, huniq, hconv⟩ := extremal_class1 hk0
  obtain rfl : g = g₀ := huniq g hg
  have hlim := hconv P hP
  have hgd := hg.1.type.diff
  let x : ℕ → ℝ := fun n => 2 * ((n : ℝ) + 1) * Real.arcsin (z / (2 * n + k))
  have hx : Tendsto x atTop (𝓝 z) := arcsin_scaled k z
  have hxc : Tendsto (fun n => (x n : ℂ)) atTop (𝓝 (z : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hx
  have hN : Tendsto (fun n : ℕ => (2 * n + k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have hM : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hsin : ∀ᶠ n : ℕ in atTop, Real.sin ((2 * ((n : ℝ) + 1))⁻¹ * x n) = z / (2 * n + k) := by
    filter_upwards [hN.eventually_gt_atTop |z|] with n hn
    have hN0 : (0 : ℝ) < 2 * n + k := (abs_nonneg z).trans_lt hn
    have hz : |z / (2 * n + k)| < 1 := by rw [abs_div, abs_of_pos hN0, div_lt_one hN0]; exact hn
    have hz' := abs_lt.mp hz
    simp only [x]
    rw [inv_mul_cancel_left₀ (by have := hM n; positivity), Real.sin_arcsin hz'.1.le hz'.2.le]
  have hsq : ∀ n : ℕ, (z / (2 * n + k)) ^ 2 = ((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2 := fun n => by rw [div_pow]; ring
  have hgn : ∀ n, Differentiable ℂ (gfun (P n) ((n : ℝ) + 1)) := fun n =>
    (gfun_type (hP n).deg (hM n) (by linarith)).diff
  have h1 : Tendsto (fun n => gfun (P n) ((n : ℝ) + 1) (x n : ℂ)) atTop (𝓝 (g z)) :=
    hlim.tendsto_comp hgd.continuous.continuousAt hxc
  have hder : TendstoLocallyUniformly (fun n : ℕ => deriv (gfun (P n) ((n : ℝ) + 1))) (deriv g) atTop :=
    tendstoLocallyUniformlyOn_univ.mp ((tendstoLocallyUniformlyOn_univ.mpr hlim).deriv
      (Eventually.of_forall fun n => (hgn n).differentiableOn) isOpen_univ)
  have h2 : Tendsto (fun n => deriv (gfun (P n) ((n : ℝ) + 1)) (x n : ℂ)) atTop (𝓝 (deriv g z)) :=
    hder.tendsto_comp hgd.deriv.continuous.continuousAt hxc
  have hMt : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h3 := (cos_scaled_tlu hMt).tendsto_comp (continuous_const.continuousAt) hxc
  have h4 := (sin_scaled_tlu hMt).tendsto_comp (continuous_id.continuousAt) hxc
  constructor
  · refine ((Complex.continuous_re.tendsto _).comp h1).congr' ?_
    filter_upwards [hsin] with n hn
    simp only [Function.comp, gfun_ofReal, Complex.ofReal_re, hn, hsq]
  · -- divide the identity for the critical polynomial by the cosine
    have h5 := (((h3.const_mul (((k : ℕ) : ℝ) : ℂ)).mul h1).add (h4.mul h2)).div h3 one_ne_zero
    rw [mul_one, div_one] at h5
    have h6 := (Complex.continuous_re.tendsto _).comp h5
    have e : (((((k : ℕ) : ℝ) : ℂ) * g z + id (z : ℂ) * deriv g z)).re = (k * g z + z * deriv g z).re := by simp
    rw [show (𝓝 (k * g z + z * deriv g z).re) = 𝓝 ((((k : ℕ) : ℝ) : ℂ) * g z + (z : ℂ) * deriv g z).re by simp]
    refine h6.congr' ?_
    have h7 := h3.eventually_ne one_ne_zero
    filter_upwards [hsin, h7] with n hn hc
    simp only [Function.comp, Pi.div_apply]
    rw [crit_identity (k : ℝ) (P n) (hM n), mul_div_cancel_left₀ _ hc, ← Complex.ofReal_mul, ← Complex.ofReal_sin, hn,
      ← Complex.ofReal_pow, evalC_ofReal, hsq]
    have : (2 * (((critPoly ((k : ℝ) / 2) (P n)).eval (((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2) : ℝ) : ℂ)) =
        ((2 * (critPoly ((k : ℝ) / 2) (P n)).eval (((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]

/-- Monic polynomials of degree `d` that converge at `d + 1` points converge coefficientwise to a monic polynomial of degree `d`. -/
lemma monic_limit {d : ℕ} {W : ℕ → ℝ[X]} (hm : ∀ n, (W n).Monic) (hd : ∀ n, (W n).natDegree = d) {x : Fin (d + 1) → ℝ}
    (hx : Function.Injective x) {w : Fin (d + 1) → ℝ} (h : ∀ i, Tendsto (fun n => (W n).eval (x i)) atTop (𝓝 (w i))) :
    ∃ V : ℝ[X], V.Monic ∧ V.natDegree = d ∧ (∀ j, Tendsto (fun n => (W n).coeff j) atTop (𝓝 (V.coeff j))) ∧
      ∀ s, Tendsto (fun n => (W n).eval s) atTop (𝓝 (V.eval s)) := by
  let I : (Fin (d + 1) → ℝ) → ℝ[X] := fun v => ∑ i, C (v i) * SmoothProof.lagrangeBasisPoly x i
  have hId : ∀ v, (I v).natDegree ≤ d := fun v => natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (SmoothProof.lagrangeBasisPoly_natDegree_le x i)
  have hWI : ∀ n, W n = I fun i => (W n).eval (x i) := by
    intro n
    refine sub_eq_zero.mp (SmoothProof.poly_eq_zero_of_roots ((natDegree_sub_le _ _).trans (max_le (hd n).le (hId _))) hx
      fun j => ?_)
    rw [eval_sub, eval_finsetSum, Finset.sum_eq_single j]
    · rw [eval_mul, eval_C, SmoothProof.lagrangeBasisPoly_eval_self hx, mul_one, sub_self]
    · intro i _ hij
      rw [eval_mul, SmoothProof.lagrangeBasisPoly_eval_other x (Ne.symm hij), mul_zero]
    · simp
  have hc : ∀ j, Tendsto (fun n => (W n).coeff j) atTop (𝓝 ((I w).coeff j)) := by
    intro j
    have e : ∀ v, (I v).coeff j = ∑ i, v i * (SmoothProof.lagrangeBasisPoly x i).coeff j := fun v => by
      simp only [I, finsetSum_coeff, coeff_C_mul]
    rw [e]
    refine (tendsto_finsetSum _ fun i _ => (h i).mul_const _).congr fun n => ?_
    conv_rhs => rw [hWI n]
    rw [e]
  have hdc : (I w).coeff d = 1 := by
    refine tendsto_nhds_unique (hc d) (tendsto_const_nhds.congr fun n => ?_)
    have := (hm n).leadingCoeff
    rw [leadingCoeff, hd n] at this; exact this.symm
  have hdeg : (I w).natDegree = d := le_antisymm (hId w) (le_natDegree_of_ne_zero (by rw [hdc]; exact one_ne_zero))
  refine ⟨I w, by rw [Monic, leadingCoeff, hdeg, hdc], hdeg, hc, fun s => ?_⟩
  have e : ∀ Q : ℝ[X], Q.natDegree = d → Q.eval s = ∑ i ∈ Finset.range (d + 1), Q.coeff i * s ^ i := fun Q hQ => by
    rw [eval_eq_sum_range, hQ]
  rw [e _ hdeg]
  exact (tendsto_finsetSum _ fun i _ => (hc i).mul_const _).congr fun n => (e _ (hd n)).symm

/-- `ν^k C_{k,n,1} → E₁(k)`, `ν = n + k/2`. -/
lemma nu_const_tendsto {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => ((n : ℝ) + k / 2) ^ k * finiteConst k n .class1) atTop (𝓝 (limitConst k .class1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := limit_shift hk0 .class1
  have hM : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => 1 + ((k : ℝ) / 2 - 1) / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hM)
  rw [add_zero] at h2
  have h3 := (h2.pow k).mul h1
  rw [one_pow, one_mul] at h3
  refine h3.congr fun n => ?_
  have h4 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h5 : 1 + ((k : ℝ) / 2 - 1) / ((n : ℝ) + 1) = ((n : ℝ) + k / 2) / ((n : ℝ) + 1) := by field_simp; ring
  rw [h5, Real.rpow_natCast, div_pow]
  field_simp

/-- The derivative of a function that is real on the real line is real there. -/
lemma deriv_im_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h : ∀ x : ℝ, (g x).im = 0) (x : ℝ) : (deriv g x).im = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => g t) (deriv g x) x := (hg x).hasDerivAt.comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => (g t).im) (deriv g x).im x :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h1)
  have h3 : (fun t : ℝ => (g t).im) = fun _ => 0 := funext h
  rw [h3] at h2
  exact h2.unique (hasDerivAt_const x 0)

lemma evalC_differentiable (W : ℝ[X]) : Differentiable ℂ (evalC W) := fun _ => (W.hasDerivAt_aeval _).differentiableAt

/-- The first-order equation behind (4.2): with `D = k g + z g'`, `D' W(z²) + z D W'(z²) = -z^{2k-1} g`. -/
lemma first_order_equation {k : ℕ} (hk : 1 ≤ k) {g : ℂ → ℂ} (hgd : Differentiable ℂ g) (h1 : g 0 = 1) {E : ℝ} {W : ℝ[X]}
    (hident : ∀ z : ℂ, (E : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2 = (k * g z + z * deriv g z) ^ 2 * evalC W (z ^ 2)) (z : ℂ) :
    deriv (fun z => k * g z + z * deriv g z) z * evalC W (z ^ 2) +
      z * (k * g z + z * deriv g z) * evalC (derivative W) (z ^ 2) = -(z ^ (2 * k - 1) * g z) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  let D : ℂ → ℂ := fun z => k * g z + z * deriv g z
  have hDd : Differentiable ℂ D := (hgd.const_mul _).add (differentiable_id.mul hgd.deriv)
  obtain ⟨δ, hδ, hD0⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → D t ≠ 0 := by
    have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), D w ≠ 0 := hDd.continuous.continuousAt.eventually_ne (by simp [D, h1, hk0])
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.mp h2
    exact ⟨δ, hδ, fun t ht0 ht1 => h3 (by simpa [abs_of_pos ht0] using ht1)⟩
  change deriv D z * evalC W (z ^ 2) + z * D z * evalC (derivative W) (z ^ 2) = -(z ^ (2 * k - 1) * g z)
  revert z
  have hWc : ∀ z : ℂ, HasDerivAt (fun z : ℂ => evalC W (z ^ 2)) (evalC (derivative W) (z ^ 2) * (2 * z)) z := fun z => by
    have h1 : HasDerivAt (evalC W) (evalC (derivative W) (z ^ 2)) (z ^ 2) := W.hasDerivAt_aeval _
    have h2 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    exact h1.comp z h2
  have h1 : ∀ z : ℂ, D z * (deriv D z * evalC W (z ^ 2) + z * D z * evalC (derivative W) (z ^ 2)) =
      D z * -(z ^ (2 * k - 1) * g z) := by
    intro z
    have h2 : HasDerivAt (fun z : ℂ => (E : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2)
        (-((2 * k : ℕ) * z ^ (2 * k - 1) * g z ^ 2 + z ^ (2 * k) * (2 * g z * deriv g z))) z := by
      have h3 := ((hasDerivAt_pow (2 * k) z).mul ((hgd z).hasDerivAt.pow 2)).const_sub ((E : ℂ) ^ 2)
      refine HasDerivAt.congr_deriv (f := fun z : ℂ => (E : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2) h3 ?_
      simp
    have h3 : HasDerivAt (fun z : ℂ => D z ^ 2 * evalC W (z ^ 2))
        (2 * D z * deriv D z * evalC W (z ^ 2) + D z ^ 2 * (evalC (derivative W) (z ^ 2) * (2 * z))) z := by
      have h4 := ((hDd z).hasDerivAt.pow 2).mul (hWc z)
      refine HasDerivAt.congr_deriv (f := fun z : ℂ => D z ^ 2 * evalC W (z ^ 2)) h4 ?_
      simp
    have h4 : (fun z : ℂ => (E : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2) = fun z => D z ^ 2 * evalC W (z ^ 2) := funext hident
    rw [h4] at h2
    have h5 := h3.unique h2
    have h6 : z ^ (2 * k) = z ^ (2 * k - 1) * z := by rw [← pow_succ]; congr 1; omega
    rw [h6] at h5
    have h7 : D z = k * g z + z * deriv g z := rfl
    push_cast at h5
    have h8 : (2 : ℂ) ≠ 0 := two_ne_zero
    apply mul_left_cancel₀ h8
    linear_combination h5 + (2 * z ^ (2 * k - 1) * g z) * h7
  have h2 : (fun z : ℂ => deriv D z * evalC W (z ^ 2) + z * D z * evalC (derivative W) (z ^ 2)) =
      fun z => -(z ^ (2 * k - 1) * g z) := by
    refine eq_of_pos ((hDd.deriv.mul ((evalC_differentiable W).comp (by fun_prop))).add
      ((differentiable_id.mul hDd).mul ((evalC_differentiable _).comp (by fun_prop))))
      (((differentiable_id.pow _).mul hgd).neg) hδ fun t ht0 ht1 => ?_
    exact mul_left_cancel₀ (hD0 t ht0 ht1) (h1 t)
  exact fun z => congrFun h2 z

/-- **Theorem 4.2, equation (4.2), degree and sign of `W`, and Lemma 5.3.** For an integer order `k ≥ 1` let `g` be the extremal
function, `E = E₁(k)` and `D = k g + z g'`. There is a real monic polynomial `W` of degree `k - 1` with
`E² - z^{2k} g(z)² = D(z)² W(z²)` for all complex `z`, `W > 0` on `[0, ∞)` and `E = k √W(0)`; no other real polynomial satisfies
the identity; and for all polynomials `W_n` as in Lemma 5.2 the coefficients of `W_n` converge to those of `W`. -/
theorem integer_order {k : ℕ} (hk : 1 ≤ k) {g : ℂ → ℂ} (hg : IsExtremal k .class1 g) :
    ∃ W : ℝ[X], W.Monic ∧ W.natDegree = k - 1 ∧
      (∀ z : ℂ, (limitConst k .class1 : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2 = (k * g z + z * deriv g z) ^ 2 * evalC W (z ^ 2)) ∧
      (∀ V : ℝ[X], (∀ z : ℂ, (limitConst k .class1 : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2 =
        (k * g z + z * deriv g z) ^ 2 * evalC V (z ^ 2)) → V = W) ∧
      (∀ s : ℝ, 0 ≤ s → 0 < W.eval s) ∧ limitConst k .class1 = k * Real.sqrt (W.eval 0) ∧
      ∀ (P Wn : ℕ → ℝ[X]), (∀ n, IsPolyMin ((k : ℝ) / 2) n (P n)) → (∀ n, (Wn n).Monic) → (∀ n, (Wn n).natDegree = k - 1) →
        (∀ (n : ℕ) (z : ℝ), (((n : ℝ) + k / 2) ^ k * finiteConst k n .class1) ^ 2 - (phiPoly k n (P n)).eval z ^ 2 =
          (2 * (critPoly ((k : ℝ) / 2) (P n)).eval (((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2)) ^ 2 *
            (1 - ((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2) * (Wn n).eval (z ^ 2)) →
        ∀ j, Tendsto (fun n => (Wn n).coeff j) atTop (𝓝 (W.coeff j)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hE := limitConst_pos hk0 .class1
  have hEt := nu_const_tendsto hk
  set E := limitConst k .class1 with hEdef
  obtain ⟨p, x, hp0, hpx, _, _, _, hcrit, hheight⟩ := extremal_structure hk0 hg
  have hcrit' : ∀ z : ℂ, (k : ℂ) * g z + z * deriv g z = 0 ↔ ∃ i, z = p i ∨ z = -(p i : ℂ) := by simpa using hcrit
  have hgd := hg.1.type.diff
  let D : ℂ → ℂ := fun z => k * g z + z * deriv g z
  have hDd : Differentiable ℂ D := (hgd.const_mul _).add (differentiable_id.mul hgd.deriv)
  have hgr : ∀ t : ℝ, g t = (((g t).re : ℝ) : ℂ) := fun t => by apply Complex.ext <;> simp [hg.1.real t]
  have hDim : ∀ t : ℝ, (D t).im = 0 := fun t => by
    simp [D, hg.1.real t, deriv_im_zero hgd hg.1.real t]
  have hDr : ∀ t : ℝ, D t = (((D t).re : ℝ) : ℂ) := fun t => by apply Complex.ext <;> simp [hDim t]
  -- `D ≠ 0` on `(0, p 0)`
  have hpm : ∀ i, p 0 ≤ p i := fun i =>
    (strictMono_nat_of_lt_succ fun i => (hpx i).1.trans (hpx i).2).monotone (Nat.zero_le i)
  have hD0 : ∀ t : ℝ, 0 < t → t < p 0 → (D t).re ≠ 0 := by
    intro t ht0 ht1 h
    have h1 : D t = 0 := by rw [hDr, h, Complex.ofReal_zero]
    obtain ⟨i, hi | hi⟩ := (hcrit' t).mp h1
    · have : t = p i := by exact_mod_cast hi
      linarith [hpm i]
    · have : t = -p i := by exact_mod_cast hi
      linarith [hpm i]
  have hbound : ∀ t : ℝ, 0 ≤ t → (t ^ k * (g t).re) ^ 2 ≤ E ^ 2 := by
    intro t ht
    have h1 := hg.2 t
    rw [abs_of_nonneg ht, Real.rpow_natCast, hgr t, Complex.norm_real, Real.norm_eq_abs] at h1
    rw [← sq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht k)]
    exact pow_le_pow_left₀ (by positivity) h1 2
  -- the limit of the finite identity
  have hεt : ∀ z : ℝ, Tendsto (fun n : ℕ => 1 - ((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2) atTop (𝓝 1) := by
    intro z
    have hN : Tendsto (fun n : ℕ => (2 * n + k : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have h1 := (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hN)).mul_const (z ^ 2)
    have h2 := h1.const_sub 1
    rw [zero_mul, sub_zero] at h2
    exact h2
  have hvals : ∀ (P Wn : ℕ → ℝ[X]), (∀ n, IsPolyMin ((k : ℝ) / 2) n (P n)) →
      (∀ (n : ℕ) (z : ℝ), (((n : ℝ) + k / 2) ^ k * finiteConst k n .class1) ^ 2 - (phiPoly k n (P n)).eval z ^ 2 =
          (2 * (critPoly ((k : ℝ) / 2) (P n)).eval (((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2)) ^ 2 *
            (1 - ((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2) * (Wn n).eval (z ^ 2)) →
      ∀ z : ℝ, (D z).re ≠ 0 → Tendsto (fun n => (Wn n).eval (z ^ 2)) atTop
        (𝓝 ((E ^ 2 - (z ^ k * (g z).re) ^ 2) / ((D z).re ^ 2 * 1))) := by
    intro P Wn hP hid z hz
    obtain ⟨h1, h2⟩ := values_limit hk hg hP z
    have h3 : Tendsto (fun n => (phiPoly k n (P n)).eval z) atTop (𝓝 (z ^ k * (g z).re)) :=
      (h1.const_mul (z ^ k)).congr fun n => (phiPoly_eval k n (P n) z).symm
    have h4 := (h2.pow 2).mul (hεt z)
    have h5 : (D z).re ^ 2 * 1 ≠ 0 := by rw [mul_one]; exact pow_ne_zero 2 hz
    refine (((hEt.pow 2).sub (h3.pow 2)).div h4 h5).congr' ?_
    filter_upwards [h4.eventually_ne h5] with n hn
    simp only [Pi.div_apply]
    rw [hid n z, mul_div_cancel_left₀ _ hn]
  choose P hP using exists_polyMin (half_pos hk0)
  choose Wn hW1 hW2 _ hW4 _ _ _ _ _ _ _ using fun n => finite_shape hk (hP n)
  -- `k` nodes in `(0, p 0)`
  let z : Fin (k - 1 + 1) → ℝ := fun i => p 0 * (((i : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)
  have hz0 : ∀ i, 0 < z i := fun i => by simp only [z]; positivity
  have hz1 : ∀ i, z i < p 0 := fun i => by
    simp only [z]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ k := by have := i.2; exact_mod_cast (by omega : (i : ℕ) + 1 ≤ k)
    exact mul_lt_mul_of_pos_left (by linarith) hp0
  have hzinj : Function.Injective fun i => z i ^ 2 := by
    intro i j hij
    have h1 : z i = z j := by
      have := (sq_eq_sq₀ (hz0 i).le (hz0 j).le).mp hij; exact this
    simp only [z] at h1
    have h2 : ((i : ℕ) : ℝ) = (j : ℕ) := by
      field_simp at h1; linarith
    exact Fin.ext (by exact_mod_cast h2)
  obtain ⟨W, hWm, hWd, _, hWe⟩ := monic_limit hW1 hW2 hzinj fun i =>
    hvals P Wn hP hW4 (z i) (hD0 _ (hz0 i) (hz1 i))
  have hident : ∀ z : ℂ, (E : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2 = D z ^ 2 * evalC W (z ^ 2) := by
    have h1 : (fun z : ℂ => (E : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2) = fun z => D z ^ 2 * evalC W (z ^ 2) := by
      refine eq_of_pos (δ := 1) (by fun_prop) ((hDd.pow 2).mul ((evalC_differentiable W).comp (by fun_prop))) one_pos
        fun t ht _ => ?_
      obtain ⟨h1, h2⟩ := values_limit hk hg hP t
      have h3 : Tendsto (fun n => (phiPoly k n (P n)).eval t) atTop (𝓝 (t ^ k * (g t).re)) :=
        (h1.const_mul (t ^ k)).congr fun n => (phiPoly_eval k n (P n) t).symm
      have h4 := ((h2.pow 2).mul (hεt t)).mul (hWe (t ^ 2))
      have h5 := tendsto_nhds_unique ((hEt.pow 2).sub (h3.pow 2)) (h4.congr fun n => (hW4 n t).symm)
      rw [mul_one] at h5
      have h6 : D t ^ 2 * evalC W ((t : ℂ) ^ 2) = (((D t).re ^ 2 * W.eval (t ^ 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, evalC_ofReal, hDr t]; push_cast; simp
      rw [h6]
      have h7 : (E : ℂ) ^ 2 - (t : ℂ) ^ (2 * k) * g t ^ 2 = ((E ^ 2 - (t ^ k * (g t).re) ^ 2 : ℝ) : ℂ) := by
        rw [hgr t]; push_cast; simp only [Complex.ofReal_re]; ring
      rw [h7]
      exact congrArg _ h5
    exact fun z => congrFun h1 z
  have hreal : ∀ t : ℝ, E ^ 2 - (t ^ k * (g t).re) ^ 2 = (D t).re ^ 2 * W.eval (t ^ 2) := by
    intro t
    have h1 := hident t
    rw [← Complex.ofReal_pow t 2, evalC_ofReal, hDr t, hgr t] at h1
    have h2 : ((E ^ 2 - (t ^ k * (g t).re) ^ 2 : ℝ) : ℂ) = (((D t).re ^ 2 * W.eval (t ^ 2) : ℝ) : ℂ) := by
      push_cast
      rw [← h1]; ring
    exact_mod_cast h2
  have hE2 : E ^ 2 = (k : ℝ) ^ 2 * W.eval 0 := by
    have h1 := hident 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, show 2 * k ≠ 0 by omega, zero_mul, sub_zero, D,
      hg.1.one, mul_one, add_zero] at h1
    have h2 := evalC_ofReal W 0
    rw [Complex.ofReal_zero] at h2
    rw [h2] at h1
    exact_mod_cast h1
  have hW0 : 0 < W.eval 0 := by
    have : 0 < (k : ℝ) ^ 2 * W.eval 0 := by rw [← hE2]; positivity
    exact (mul_pos_iff_of_pos_left (by positivity)).mp this
  have hode : ∀ z : ℂ, deriv D z * evalC W (z ^ 2) + z * D z * evalC (derivative W) (z ^ 2) = -(z ^ (2 * k - 1) * g z) :=
    fun z => first_order_equation hk hgd hg.1.one hident z
  -- positivity
  have hnn : ∀ t : ℝ, 0 < t → 0 ≤ W.eval (t ^ 2) := by
    intro t ht
    by_contra hneg
    push Not at hneg
    have h1 : ∀ᶠ s : ℝ in 𝓝 t, W.eval (s ^ 2) < 0 :=
      ((SmoothProof.poly_continuous W).comp (continuous_pow 2)).continuousAt.eventually (gt_mem_nhds hneg)
    have h2 : ∀ᶠ s : ℝ in 𝓝 t, 0 < s := lt_mem_nhds ht
    -- near `t` the function `D` vanishes identically, impossible for an entire function with `D ≠ 0` near `0`
    have h3 : ∀ᶠ s : ℝ in 𝓝 t, D s = 0 := by
      filter_upwards [h1, h2] with s hs hs0
      have h4 := hreal s
      have h5 := hbound s hs0.le
      have h6 : (D s).re ^ 2 = 0 := by nlinarith [sq_nonneg (D s).re]
      rw [hDr, pow_eq_zero_iff two_ne_zero |>.mp h6, Complex.ofReal_zero]
    have h4 : ∃ᶠ w in 𝓝[≠] (t : ℂ), D w = 0 := by
      have ht' : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] t) (𝓝[≠] (t : ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact fun h => hs (Set.mem_singleton_iff.mpr (by exact_mod_cast Set.mem_singleton_iff.mp h))
      exact ht'.frequently (h3.filter_mono nhdsWithin_le_nhds).frequently
    have han : AnalyticOnNhd ℂ D Set.univ := fun y _ => hDd.analyticAt y
    have h5 := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ _) h4 (Set.mem_univ 0)
    simp [D, hg.1.one] at h5
    omega
  have hpos : ∀ s : ℝ, 0 ≤ s → 0 < W.eval s := by
    intro s hs
    rcases hs.eq_or_lt with h0 | h0
    · rw [← h0]; exact hW0
    set t := Real.sqrt s with ht
    have ht0 : 0 < t := Real.sqrt_pos.mpr h0
    have hts : t ^ 2 = s := Real.sq_sqrt hs
    refine lt_of_le_of_ne (by rw [← hts]; exact hnn t ht0) fun hz => ?_
    have hWt : W.eval (t ^ 2) = 0 := by rw [hts]; exact hz.symm
    -- `(t^k g(t))² = E²` is a maximum, so `D(t) = 0`; then the first-order equation gives `g(t) = 0`
    have h1 := hreal t
    rw [hWt, mul_zero] at h1
    have h2 : HasDerivAt (fun r : ℝ => (r ^ k * (g r).re) ^ 2)
        (2 * (t ^ k * (g t).re) * (t ^ (k - 1) * (D t).re)) t := by
      have h3 : HasDerivAt (fun r : ℝ => (g r).re) (deriv g t).re t := (hgd t).hasDerivAt.real_of_complex
      have h4 := ((hasDerivAt_pow k t).mul h3).pow 2
      refine HasDerivAt.congr_deriv (f := fun r : ℝ => (r ^ k * (g r).re) ^ 2) h4 ?_
      have h5 : (D t).re = k * (g t).re + t * (deriv g t).re := by simp [D]
      have h6 : t ^ k = t ^ (k - 1) * t := by rw [← pow_succ]; congr 1; omega
      rw [h5]
      simp only [Pi.mul_apply, h6]
      push_cast; ring
    have h3 : IsLocalMax (fun r : ℝ => (r ^ k * (g r).re) ^ 2) t := by
      filter_upwards [lt_mem_nhds ht0] with r hr
      have := hbound r hr.le
      linarith
    have h4 := h3.hasDerivAt_eq_zero h2
    have h5 : t ^ k * (g t).re ≠ 0 := by
      intro h6; rw [h6] at h1; nlinarith
    have h6 : (D t).re = 0 := by
      rcases mul_eq_zero.mp h4 with h7 | h7
      · exact absurd (by linarith : t ^ k * (g t).re = 0) h5
      · exact (mul_eq_zero.mp h7).resolve_left (pow_pos ht0 _).ne'
    have h7 := hode t
    rw [← Complex.ofReal_pow t 2, evalC_ofReal, hWt, hDr t, h6, Complex.ofReal_zero, mul_zero, mul_zero, zero_mul, zero_add] at h7
    have h8 : (t : ℂ) ^ (2 * k - 1) * g t = 0 := neg_eq_zero.mp h7.symm
    have h9 : g t = 0 := (mul_eq_zero.mp h8).resolve_left (pow_ne_zero _ (by exact_mod_cast ht0.ne'))
    exact h5 (by rw [h9, Complex.zero_re, mul_zero])
  refine ⟨W, hWm, hWd, hident, fun V hV => ?_, hpos, ?_, fun P' Wn' hP' h1 h2 h3 => ?_⟩
  · refine Polynomial.eq_of_infinite_eval_eq V W (((Set.Ioo_infinite (show (0 : ℝ) < p 0 ^ 2 by positivity))).mono ?_)
    rintro s ⟨hs0, hs1⟩
    set t := Real.sqrt s with ht
    have ht0 : 0 < t := Real.sqrt_pos.mpr hs0
    have hts : t ^ 2 = s := Real.sq_sqrt hs0.le
    have ht1 : t < p 0 := lt_of_pow_lt_pow_left₀ 2 hp0.le (by rw [hts]; exact hs1)
    have h1 := (hV t).symm.trans (hident t)
    have h2 := mul_left_cancel₀ (pow_ne_zero 2 (by rw [hDr]; exact_mod_cast hD0 t ht0 ht1 : D t ≠ 0)) h1
    rw [← Complex.ofReal_pow, evalC_ofReal, evalC_ofReal, hts] at h2
    exact_mod_cast h2
  · rw [← Real.sqrt_sq hE.le, hE2, Real.sqrt_mul (by positivity), Real.sqrt_sq hk0.le]
  · obtain ⟨W', _, hW'd, hc, he⟩ := monic_limit h1 h2 hzinj fun i => hvals P' Wn' hP' h3 (z i) (hD0 _ (hz0 i) (hz1 i))
    have hWW : W' = W := by
      refine sub_eq_zero.mp (SmoothProof.poly_eq_zero_of_roots (n := k - 1) (x := fun i => z i ^ 2) ?_ hzinj fun i => ?_)
      · exact (natDegree_sub_le _ _).trans (max_le hW'd.le hWd.le)
      · have h4 := tendsto_nhds_unique (he (z i ^ 2)) (hvals P' Wn' hP' h3 (z i) (hD0 _ (hz0 i) (hz1 i)))
        have h5 := tendsto_nhds_unique (hWe (z i ^ 2)) (hvals P Wn hP hW4 (z i) (hD0 _ (hz0 i) (hz1 i)))
        rw [eval_sub, h4, h5, sub_self]
    rw [← hWW]; exact hc

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.values_limit
#print axioms DiscreteSmoothing.Limit.monic_limit
#print axioms DiscreteSmoothing.Limit.integer_order
