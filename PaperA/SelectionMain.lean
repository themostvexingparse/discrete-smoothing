import PaperA.Selection

/-!
# The selection rule for integer orders (Theorem 4.2(1)), conclusion
-/

open Complex Filter Topology Metric Set Polynomial

namespace DiscreteSmoothing.Limit

/-- A solution of the identity of Theorem 4.2. -/
structure Sol (k : ℕ) (E : ℝ) (W : ℝ[X]) (g : ℂ → ℂ) : Prop where
  hk : 1 ≤ k
  monic : W.Monic
  deg : W.natDegree = k - 1
  E0 : 0 < E
  diff : Differentiable ℂ g
  even : ∀ z, g (-z) = g z
  one : g 0 = 1
  real : ∀ x : ℝ, (g x).im = 0
  id : ∀ z : ℂ, (E : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2 = (k * g z + z * deriv g z) ^ 2 * evalC W (z ^ 2)

namespace Sol

variable {k : ℕ} {E : ℝ} {W : ℝ[X]} {g : ℂ → ℂ}

/-- `D = k g + z g'`. -/
noncomputable def D (k : ℕ) (g : ℂ → ℂ) (z : ℂ) : ℂ := k * g z + z * deriv g z

lemma D_diff (k : ℕ) (h : Differentiable ℂ g) : Differentiable ℂ (D k g) := (h.const_mul _).add (differentiable_id.mul h.deriv)

lemma k0 (h : Sol k E W g) : (0 : ℝ) < k := by exact_mod_cast h.hk

lemma kc (h : Sol k E W g) : (k : ℂ) ≠ 0 := by exact_mod_cast h.k0.ne'

lemma Ec (h : Sol k E W g) : (E : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast h.E0.ne')

lemma D_zero (h : Sol k E W g) : D k g 0 = k := by simp [D, h.one]

/-- At a zero of `D`. -/
lemma at_D (h : Sol k E W g) {z : ℂ} (hz : D k g z = 0) : z ≠ 0 ∧ g z ≠ 0 ∧ z ^ (2 * k) * g z ^ 2 = (E : ℂ) ^ 2 ∧
    deriv (D k g) z * evalC W (z ^ 2) = -(z ^ (2 * k - 1) * g z) ∧ deriv (D k g) z ≠ 0 ∧ evalC W (z ^ 2) ≠ 0 := by
  have h0 : z ≠ 0 := by rintro rfl; rw [h.D_zero] at hz; exact h.kc hz
  have h1 := h.id z
  change _ = D k g z ^ 2 * _ at h1
  rw [hz, zero_pow two_ne_zero, zero_mul, sub_eq_zero] at h1
  have hg0 : g z ≠ 0 := by
    intro h2; rw [h2] at h1; exact h.Ec (by rw [h1]; ring)
  have h2 := first_order_equation h.hk h.diff h.one h.id z
  change deriv (D k g) z * _ + z * D k g z * _ = _ at h2
  rw [hz, mul_zero, zero_mul, add_zero] at h2
  have h3 : -(z ^ (2 * k - 1) * g z) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h0) hg0)
  rw [← h2] at h3
  exact ⟨h0, hg0, h1.symm, h2, left_ne_zero_of_mul h3, right_ne_zero_of_mul h3⟩

lemma g_simple (h : Sol k E W g) {z : ℂ} (hz : g z = 0) : z ≠ 0 ∧ deriv g z ≠ 0 := by
  constructor
  · rintro rfl; rw [h.one] at hz; exact one_ne_zero hz
  · intro h1
    have h2 := h.id z
    rw [hz, h1] at h2
    exact h.Ec (by linear_combination h2)

lemma greal (h : Sol k E W g) (x : ℝ) : g x = (((g x).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [h.real x]

lemma Dreal (h : Sol k E W g) (x : ℝ) : D k g x = (((D k g x).re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp
  · simp [D, h.real x, deriv_im_zero h.diff h.real x]

/-- The identity on the real line. -/
lemma id_real (h : Sol k E W g) (x : ℝ) : E ^ 2 - (x ^ k * (g x).re) ^ 2 = (D k g x).re ^ 2 * W.eval (x ^ 2) := by
  have h1 := h.id x
  change _ = D k g x ^ 2 * _ at h1
  rw [← Complex.ofReal_pow x 2, evalC_ofReal, h.Dreal x, h.greal x] at h1
  have h2 : ((E ^ 2 - (x ^ k * (g x).re) ^ 2 : ℝ) : ℂ) = (((D k g x).re ^ 2 * W.eval (x ^ 2) : ℝ) : ℂ) := by
    push_cast; rw [← h1, mul_pow, ← pow_mul, mul_comm k 2]
  exact_mod_cast h2

/-- `|x^k g(x)| ≤ E` on the real line. -/
lemma bound_real (h : Sol k E W g) (x : ℝ) : (x ^ k * (g x).re) ^ 2 ≤ E ^ 2 := by
  -- `W(x²) > 0` for large `|x|`
  have hpos : ∃ X : ℝ, 0 < X ∧ ∀ y : ℝ, X ≤ |y| → 0 ≤ W.eval (y ^ 2) := by
    rcases Nat.eq_zero_or_pos W.natDegree with h0 | h0
    · refine ⟨1, one_pos, fun y _ => ?_⟩
      rw [eq_one_of_monic_natDegree_zero h.monic h0]; simp
    · have h1 : Tendsto (fun x => W.eval x) atTop atTop := W.tendsto_atTop_of_leadingCoeff_nonneg
        (natDegree_pos_iff_degree_pos.mp h0) (by rw [h.monic.leadingCoeff]; exact zero_le_one)
      obtain ⟨Y, hY⟩ := (h1.eventually_ge_atTop 0).exists_forall_of_atTop
      refine ⟨max 1 Y, by positivity, fun y hy => hY _ ?_⟩
      have h2 : 1 ≤ |y| := (le_max_left _ _).trans hy
      have h3 : Y ≤ |y| := (le_max_right _ _).trans hy
      rw [← sq_abs]; nlinarith
  obtain ⟨X, hX, hXW⟩ := hpos
  have hbig : ∀ y : ℝ, X ≤ |y| → (y ^ k * (g y).re) ^ 2 ≤ E ^ 2 := fun y hy => by
    have := h.id_real y
    nlinarith [mul_nonneg (sq_nonneg (D k g y).re) (hXW y hy)]
  rcases le_or_gt X |x| with hx | hx
  · exact hbig x hx
  -- an interior maximum has the value `E²`
  let φ : ℝ → ℝ := fun y => y ^ k * (g y).re
  have hφd : ∀ y : ℝ, HasDerivAt φ (y ^ (k - 1) * (D k g y).re) y := fun y => by
    have e1 : HasDerivAt (fun y : ℝ => (g y).re) (deriv g y).re y := (h.diff y).hasDerivAt.real_of_complex
    refine ((hasDerivAt_pow k y).mul e1).congr_deriv ?_
    have e2 : (D k g y).re = k * (g y).re + y * (deriv g y).re := by
      simp [D, h.real y, deriv_im_zero h.diff h.real y]
    have e3 : y ^ k = y ^ (k - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel h.hk]
    rw [e2, e3]; ring
  have hφc : Continuous fun y => φ y ^ 2 := (continuous_iff_continuousAt.mpr fun y => (hφd y).continuousAt).pow 2
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (-X) X) ⟨0, by constructor <;> linarith⟩ hφc.continuousOn
  have hx' : x ∈ Icc (-X) X := by have := abs_lt.mp hx; exact ⟨this.1.le, this.2.le⟩
  refine le_trans (hmax hx') ?_
  change φ y ^ 2 ≤ E ^ 2
  by_cases hyb : |y| = X
  · exact hbig y hyb.ge
  have hyi : y ∈ Ioo (-X) X := by
    have h1 : |y| ≤ X := abs_le.mpr hy
    exact abs_lt.mp (lt_of_le_of_ne h1 hyb)
  have hloc : IsLocalMax (fun y => φ y ^ 2) y := (hmax.on_subset Subset.rfl).isLocalMax (Icc_mem_nhds hyi.1 hyi.2)
  have h1 := hloc.hasDerivAt_eq_zero ((hφd y).pow 2)
  have h2 : φ y * (y ^ (k - 1) * (D k g y).re) = 0 := by
    have : (2 : ℝ) * (φ y * (y ^ (k - 1) * (D k g y).re)) = 0 := by rw [← h1]; push_cast; ring
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  by_cases hφ0 : φ y = 0
  · rw [hφ0]; have := sq_nonneg E; simpa using this
  have hy0 : y ≠ 0 := by
    rintro rfl; apply hφ0; simp only [φ]; rw [zero_pow (by have := h.hk; omega), zero_mul]
  have h3 : (D k g y).re = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hφ0)).resolve_left (pow_ne_zero _ hy0)
  have h4 := h.id_real y
  rw [h3] at h4
  change φ y ^ 2 ≤ E ^ 2
  simp only [φ]; linarith

/-- `W(p²) > 0` at the real zeros of `D`. -/
lemma W_pos (h : Sol k E W g) {p : ℝ} (hp : D k g p = 0) : 0 < W.eval (p ^ 2) := by
  obtain ⟨_, _, _, _, h4, h5⟩ := h.at_D hp
  rw [← Complex.ofReal_pow, evalC_ofReal] at h5
  have hne : W.eval (p ^ 2) ≠ 0 := by exact_mod_cast h5
  by_contra hneg
  have hlt : W.eval (p ^ 2) < 0 := lt_of_le_of_ne (not_lt.mp hneg) hne
  have h6 : ∀ᶠ x : ℝ in 𝓝[≠] p, W.eval (x ^ 2) < 0 := nhdsWithin_le_nhds
    (((SmoothProof.poly_continuous W).comp (continuous_pow 2)).continuousAt.eventually_lt_const hlt)
  have h7 : ∀ᶠ x : ℝ in 𝓝[≠] p, D k g x ≠ 0 := by
    have h8 := ((D_diff k h.diff) p).hasDerivAt.eventually_ne h4 (c := 0)
    have h9 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] p) (𝓝[≠] (p : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto p).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
    exact h9.eventually h8
  obtain ⟨x, hx1, hx2⟩ := (h6.and h7).exists
  have h10 := h.id_real x
  have h11 := h.bound_real x
  have h12 : (D k g x).re ≠ 0 := fun h => hx2 (by rw [‹Sol k E W g›.Dreal x, h, Complex.ofReal_zero])
  nlinarith [mul_neg_of_pos_of_neg (pow_pos (abs_pos.mpr h12) 2) hx1, sq_abs (D k g x).re]

lemma term_re_im (ζ : ℂ) (t : ℝ) : (ζ / ((t : ℂ) ^ 2 - ζ)).im = t ^ 2 * ζ.im / Complex.normSq ((t : ℂ) ^ 2 - ζ) ∧
    (ζ / ((t : ℂ) ^ 2 - ζ)).re = (t ^ 2 * ζ.re - Complex.normSq ζ) / Complex.normSq ((t : ℂ) ^ 2 - ζ) := by
  have a1 : ((t : ℂ) ^ 2 - ζ).re = t ^ 2 - ζ.re := by rw [← Complex.ofReal_pow, Complex.sub_re, Complex.ofReal_re]
  have a2 : ((t : ℂ) ^ 2 - ζ).im = -ζ.im := by rw [← Complex.ofReal_pow, Complex.sub_im, Complex.ofReal_im, zero_sub]
  rw [Complex.div_im, Complex.div_re, a1, a2, Complex.normSq_apply ζ]
  constructor <;> ring

/-- The sums `∑ ζ/(t² - ζ)` over real `t` do not tend to a positive number if `ζ` is not real or `ζ ≤ 0`. -/
lemma sum_contra {ζ : ℂ} (hζ : ζ.im ≠ 0 ∨ ζ.re ≤ 0) {Z : ℕ → Finset ℂ} (hreal : ∀ m, ∀ x ∈ Z m, ∃ t : ℝ, x = t ∧ t ≠ 0)
    (hmono : ∀ m, ∀ x ∈ Z m, ∀ᶠ m' in atTop, x ∈ Z m') {c : ℝ} (hc : 0 < c)
    (hsum : Tendsto (fun m => ∑ x ∈ Z m, ζ / (x ^ 2 - ζ)) atTop (𝓝 (c : ℂ))) : False := by
  by_cases hζi : ζ.im = 0
  · have hζr : ζ.re ≤ 0 := hζ.resolve_left (not_not.mpr hζi)
    have h1 := (Complex.continuous_re.tendsto _).comp hsum
    have h2 : (c : ℂ).re ≤ 0 := by
      refine le_of_tendsto' h1 fun m => ?_
      simp only [Function.comp, Complex.re_sum]
      refine Finset.sum_nonpos fun x hx => ?_
      obtain ⟨t, rfl, _⟩ := hreal m x hx
      rw [(term_re_im ζ t).2]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (Complex.normSq_nonneg _)
      have := mul_nonneg (sq_nonneg t) (neg_nonneg.mpr hζr)
      have := Complex.normSq_nonneg ζ
      linarith
    rw [Complex.ofReal_re] at h2; linarith
  · have h1 := ((Complex.continuous_im.tendsto _).comp hsum).const_mul ζ.im
    have h2 : ∀ m, ∀ x ∈ Z m, 0 < ζ.im * (ζ / (x ^ 2 - ζ)).im := by
      intro m x hx
      obtain ⟨t, rfl, ht⟩ := hreal m x hx
      rw [(term_re_im ζ t).1]
      have n0 : (t : ℂ) ^ 2 - ζ ≠ 0 := by
        intro h3
        have := congrArg Complex.im h3
        rw [← Complex.ofReal_pow, Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
        exact hζi this
      have h3 : ζ.im * (t ^ 2 * ζ.im / Complex.normSq ((t : ℂ) ^ 2 - ζ)) = (t * ζ.im) ^ 2 / Complex.normSq ((t : ℂ) ^ 2 - ζ) := by ring
      rw [h3]
      exact div_pos (pow_pos (abs_pos.mpr (mul_ne_zero ht hζi)) 2 |>.trans_eq (sq_abs _)) (Complex.normSq_pos.mpr n0)
    by_cases hex : ∃ m x, x ∈ Z m
    · obtain ⟨m0, x, hx⟩ := hex
      have h3 : ζ.im * (ζ / (x ^ 2 - ζ)).im ≤ ζ.im * (c : ℂ).im := by
        refine ge_of_tendsto h1 ?_
        filter_upwards [hmono m0 x hx] with m hm
        simp only [Function.comp, Complex.im_sum]
        rw [Finset.mul_sum]
        exact Finset.single_le_sum (f := fun x => ζ.im * (ζ / (x ^ 2 - ζ)).im) (fun y hy => (h2 m y hy).le) hm
      have h4 := h2 m0 x hx
      rw [Complex.ofReal_im, mul_zero] at h3
      linarith
    · have h3 : ∀ m, ∑ x ∈ Z m, ζ / (x ^ 2 - ζ) = 0 := fun m => Finset.sum_eq_zero fun x hx => absurd ⟨m, x, hx⟩ hex
      simp only [h3] at hsum
      have := tendsto_nhds_unique hsum tendsto_const_nhds
      exact hc.ne' (by exact_mod_cast this)

/-- If all zeros of `g` are real, so are those of `D`. -/
theorem D_real_zeros (h : Sol k E W g) (hr : ∀ z, g z = 0 → z.im = 0) {w : ℂ} (hw : D k g w = 0) : w.im = 0 := by
  by_contra him
  obtain ⟨hw0, hgw, _, _, _, _⟩ := h.at_D hw
  obtain ⟨R, K, r₁, r₂, hR, hK, _, hr₂, hb, _, hb2⟩ := asymptotics h.hk h.monic h.deg h.E0 h.diff h.even h.one h.id
  have hdg0 : deriv g 0 = 0 := by
    have h1 : deriv (fun z => g (-z)) 0 = -deriv g (-0) := deriv_comp_neg g 0
    rw [funext h.even, neg_zero] at h1
    have : (2 : ℂ) * deriv g 0 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  let N : ℂ → ℂ := fun z => deriv g z * w ^ 2
  let M : ℂ → ℂ := fun z => g z * (z * (z - w))
  have hN : Differentiable ℂ N := h.diff.deriv.mul_const _
  have hM : Differentiable ℂ M := h.diff.mul (differentiable_id.mul (differentiable_id.sub_const w))
  have hMd : ∀ z, deriv M z = deriv g z * (z * (z - w)) + g z * (2 * z - w) := fun z => by
    have e1 : HasDerivAt (fun z : ℂ => z * (z - w)) (1 * (z - w) + z * 1) z := (hasDerivAt_id z).mul ((hasDerivAt_id z).sub_const w)
    have e2 : HasDerivAt M (deriv g z * (z * (z - w)) + g z * (1 * (z - w) + z * 1)) z := (h.diff z).hasDerivAt.mul e1
    rw [e2.deriv]; ring
  have hMz : ∀ z, M z = 0 ↔ g z = 0 ∨ z = 0 ∨ z = w := fun z => by
    simp only [M, mul_eq_zero, sub_eq_zero]
  have hs : ∀ z, M z = 0 → deriv M z ≠ 0 := by
    intro z hz
    rw [hMd]
    rcases (hMz z).mp hz with h1 | h1 | h1
    · obtain ⟨h2, h3⟩ := h.g_simple h1
      rw [h1, zero_mul, add_zero]
      exact mul_ne_zero h3 (mul_ne_zero h2 (sub_ne_zero.mpr fun h4 => hgw (h4 ▸ h1)))
    · subst h1; rw [h.one]; simpa using hw0
    · subst h1
      have : deriv g z * (z * (z - z)) + g z * (2 * z - z) = g z * z := by ring
      rw [this]; exact mul_ne_zero hgw hw0
  have hfin := fun m => finite_zeros h.diff (fun z hz => (h.g_simple hz).2) (r₂ m)
  let Zg : ℕ → Finset ℂ := fun m => (hfin m).toFinset
  have hZg : ∀ m z, z ∈ Zg m ↔ ‖z‖ < r₂ m ∧ g z = 0 := fun m z => by simp [Zg]
  have hfinM := fun m => finite_zeros hM hs (r₂ m)
  have hlim := residue_limit hN hM hs hr₂ (C := 2 * (K * K + k) * ‖w‖ ^ 2) (by
    filter_upwards [hb2, hr₂.eventually_gt_atTop (max R (max 1 (2 * ‖w‖)))] with m hm hbig z hz
    have hzR : R < ‖z‖ := by rw [hz]; exact (le_max_left _ _).trans_lt hbig
    have hz1 : 1 < ‖z‖ := by rw [hz]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hbig
    have hzw : 2 * ‖w‖ < ‖z‖ := by rw [hz]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hbig
    have hzn : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have e1 := hm z hz
    have e2 := (hb z hzR).2
    have hexp := Real.exp_pos |z.im|
    have hgz : g z ≠ 0 := by
      intro h0; rw [h0, mul_zero, norm_zero, mul_zero] at e1; linarith
    have hzw2 : ‖z‖ / 2 ≤ ‖z - w‖ := by have := norm_sub_norm_le z w; linarith
    have hzwn : z - w ≠ 0 := norm_pos_iff.mp (by linarith)
    refine ⟨mul_ne_zero hgz (mul_ne_zero hzn hzwn), ?_⟩
    -- `|D| ≤ K² |z| |g|`
    have e3 : ‖D k g z‖ ≤ K * K * (‖z‖ * ‖g z‖) := by
      have hp : 0 < ‖z‖ ^ (k - 1) := by positivity
      refine le_of_mul_le_mul_left ?_ hp
      have e4 : ‖z‖ ^ k = ‖z‖ ^ (k - 1) * ‖z‖ := by rw [← pow_succ, Nat.sub_add_cancel h.hk]
      rw [norm_mul, norm_pow] at e2
      rw [norm_mul, norm_pow, e4] at e1
      calc ‖z‖ ^ (k - 1) * ‖D k g z‖ ≤ K * Real.exp |z.im| := e2
        _ ≤ K * (K * (‖z‖ ^ (k - 1) * ‖z‖ * ‖g z‖)) := by gcongr
        _ = _ := by ring
    have e5 : ‖deriv g z‖ ≤ (K * K + k) * ‖g z‖ := by
      have e6 : z * deriv g z = D k g z - k * g z := by simp only [D]; ring
      have e7 : ‖z‖ * ‖deriv g z‖ ≤ ‖z‖ * ((K * K + k) * ‖g z‖) := by
        rw [← norm_mul, e6]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_natCast]
        have : (k : ℝ) * ‖g z‖ ≤ ‖z‖ * (k * ‖g z‖) := le_mul_of_one_le_left (by positivity) hz1.le
        nlinarith
      exact le_of_mul_le_mul_left e7 (by linarith)
    rw [← hz]
    simp only [N, M]
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hzp : 0 < ‖z‖ := by linarith
    calc ‖deriv g z‖ * ‖w‖ ^ 2 * ‖z‖ ^ 2 ≤ ((K * K + k) * ‖g z‖) * ‖w‖ ^ 2 * (‖z‖ * (2 * ‖z - w‖)) := by
          rw [pow_two ‖z‖]; gcongr; linarith
      _ = _ := by ring) (fun m => (hfinM m).toFinset) (fun m z => by simp)
  -- the sums over the zeros of `g`
  have hreal : ∀ m, ∀ x ∈ Zg m, ∃ t : ℝ, x = t ∧ t ≠ 0 := fun m x hx => by
    have h1 := ((hZg m x).mp hx).2
    refine ⟨x.re, by apply Complex.ext <;> simp [hr x h1], fun h2 => (h.g_simple h1).1 ?_⟩
    apply Complex.ext <;> simp [h2, hr x h1]
  set ζ : ℂ := w ^ 2 with hζ
  have hsum : Tendsto (fun m => ∑ x ∈ Zg m, ζ / (x ^ 2 - ζ)) atTop (𝓝 k) := by
    have h1 := hlim.add_const (k : ℂ)
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hr₂.eventually_gt_atTop ‖w‖] with m hm
    have hr0 : 0 < r₂ m := (norm_nonneg w).trans_lt hm
    have hZeq : (hfinM m).toFinset = insert 0 (insert w (Zg m)) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_insert, hMz, hZg]
      constructor
      · rintro ⟨a, b | b | b⟩
        · exact Or.inr (Or.inr ⟨a, b⟩)
        · exact Or.inl b
        · exact Or.inr (Or.inl b)
      · rintro (b | b | ⟨a, b⟩)
        · subst b; exact ⟨by simpa using hr0, Or.inr (Or.inl rfl)⟩
        · subst b; exact ⟨hm, Or.inr (Or.inr rfl)⟩
        · exact ⟨a, Or.inl b⟩
    have hwZ : w ∉ Zg m := fun hh => hgw ((hZg m w).mp hh).2
    have h0Z : (0 : ℂ) ∉ insert w (Zg m) := by
      rw [Finset.mem_insert]; rintro (hh | hh)
      · exact hw0 hh.symm
      · exact (h.g_simple ((hZg m 0).mp hh).2).1 rfl
    rw [hZeq, Finset.sum_insert h0Z, Finset.sum_insert hwZ]
    have t0 : N 0 / deriv M 0 = 0 := by simp only [N]; rw [hdg0]; simp
    have tw : N w / deriv M w = -k := by
      rw [hMd]
      have e1 : w * deriv g w = -(k * g w) := by
        have := hw; simp only [D] at this; linear_combination this
      have e2 : deriv g w * (w * (w - w)) + g w * (2 * w - w) = g w * w := by ring
      rw [e2, div_eq_iff (mul_ne_zero hgw hw0)]
      simp only [N]; linear_combination w * e1
    rw [t0, tw]
    -- symmetrization
    have hneg : ∑ x ∈ Zg m, N x / deriv M x = ∑ x ∈ Zg m, N (-x) / deriv M (-x) := by
      refine Finset.sum_bij' (fun x _ => -x) (fun x _ => -x) (fun x hx => ?_) (fun x hx => ?_) (fun x _ => neg_neg x) (fun x _ => neg_neg x)
        fun x _ => by rw [neg_neg]
      · rw [hZg] at hx ⊢; rw [norm_neg, h.even]; exact hx
      · rw [hZg] at hx ⊢; rw [norm_neg, h.even]; exact hx
    have hval : ∀ x ∈ Zg m, N x / deriv M x + N (-x) / deriv M (-x) = 2 * (ζ / (x ^ 2 - ζ)) := by
      intro x hx
      have g0 := ((hZg m x).mp hx).2
      obtain ⟨x0, dx⟩ := h.g_simple g0
      have g0' : g (-x) = 0 := by rw [h.even]; exact g0
      obtain ⟨_, dx'⟩ := h.g_simple g0'
      have n1 : x - w ≠ 0 := sub_ne_zero.mpr fun h4 => hgw (h4 ▸ g0)
      have n2 : x + w ≠ 0 := fun h4 => hgw (by
        have : w = -x := by linear_combination h4
        rw [this]; exact g0')
      have n3 : x ^ 2 - ζ ≠ 0 := by
        have : x ^ 2 - ζ = (x - w) * (x + w) := by rw [hζ]; ring
        rw [this]; exact mul_ne_zero n1 n2
      rw [hMd, hMd, g0, g0']
      simp only [N, zero_mul, add_zero]
      have e1 : deriv g x * w ^ 2 / (deriv g x * (x * (x - w))) = ζ / (x * (x - w)) := by rw [mul_div_mul_left _ _ dx]
      have e2 : deriv g (-x) * w ^ 2 / (deriv g (-x) * (-x * (-x - w))) = ζ / (x * (x + w)) := by
        rw [mul_div_mul_left _ _ dx']; congr 1; ring
      rw [e1, e2, div_add_div _ _ (mul_ne_zero x0 n1) (mul_ne_zero x0 n2), mul_div_assoc', div_eq_div_iff
        (mul_ne_zero (mul_ne_zero x0 n1) (mul_ne_zero x0 n2)) n3, hζ]
      ring
    have h2 : (2 : ℂ) * ∑ x ∈ Zg m, N x / deriv M x = 2 * ∑ x ∈ Zg m, ζ / (x ^ 2 - ζ) := by
      calc _ = ∑ x ∈ Zg m, N x / deriv M x + ∑ x ∈ Zg m, N (-x) / deriv M (-x) := by rw [← hneg]; ring
        _ = _ := by rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hval, Finset.mul_sum]
    linear_combination mul_left_cancel₀ two_ne_zero h2
  refine sum_contra (ζ := ζ) ?_ hreal (fun m x hx => ?_) h.k0 (by simpa using hsum)
  · by_cases hζi : ζ.im = 0
    · right
      have e1 : ζ.im = 2 * (w.re * w.im) := by rw [hζ, pow_two, Complex.mul_im]; ring
      have e2 : ζ.re = w.re ^ 2 - w.im ^ 2 := by rw [hζ, pow_two, Complex.mul_re]; ring
      have e3 : w.re = 0 := by
        rw [e1] at hζi
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hζi).resolve_left two_ne_zero)).resolve_right him
      rw [e2, e3]; nlinarith [sq_nonneg w.im]
    · exact Or.inl hζi
  · filter_upwards [hr₂.eventually_gt_atTop ‖x‖] with m' hm'
    exact (hZg m' x).mpr ⟨hm', ((hZg m x).mp hx).2⟩

/-- `g` has exponential type at most `1`. -/
theorem type_one (h : Sol k E W g) : ExpTypeLE 1 g := by
  obtain ⟨R, K, _, _, hR, hK, _, _, hb, _, _⟩ := asymptotics h.hk h.monic h.deg h.E0 h.diff h.even h.one h.id
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (max R 1)).exists_bound_of_continuousOn h.diff.continuous.continuousOn
  refine ⟨h.diff, fun ε hε => ⟨|C| + K, fun z => ?_⟩⟩
  have h1 : (1 : ℝ) ≤ Real.exp ((1 + ε) * ‖z‖) := Real.one_le_exp (by positivity)
  rcases le_or_gt ‖z‖ (max R 1) with hz | hz
  · calc ‖g z‖ ≤ C := hC z (by simpa using hz)
      _ ≤ (|C| + K) * 1 := by rw [mul_one]; linarith [le_abs_self C]
      _ ≤ _ := by gcongr
  · have hz1 : 1 < ‖z‖ := (le_max_right _ _).trans_lt hz
    have h2 := (hb z ((le_max_left _ _).trans_lt hz)).1
    rw [norm_mul, norm_pow] at h2
    have h3 : (1 : ℝ) ≤ ‖z‖ ^ k := one_le_pow₀ hz1.le
    have h4 : |z.im| ≤ (1 + ε) * ‖z‖ := (Complex.abs_im_le_norm z).trans (by nlinarith [norm_nonneg z])
    calc ‖g z‖ ≤ ‖z‖ ^ k * ‖g z‖ := le_mul_of_one_le_left (norm_nonneg _) h3
      _ ≤ K * Real.exp |z.im| := h2
      _ ≤ (|C| + K) * Real.exp ((1 + ε) * ‖z‖) := by
          gcongr
          · linarith [abs_nonneg C]

/-- `z^k` times a function of type `1` has type `1`. -/
lemma pow_mul_type (k : ℕ) {f : ℂ → ℂ} (hf : ExpTypeLE 1 f) : ExpTypeLE 1 fun z => z ^ k * f z := by
  have hid : ExpTypeLE 0 (fun z : ℂ => z) := by
    refine ⟨differentiable_id, fun ε hε => ⟨ε⁻¹, fun z => ?_⟩⟩
    have := Real.add_one_le_exp ((0 + ε) * ‖z‖)
    rw [zero_add] at this ⊢
    rw [inv_mul_eq_div, le_div_iff₀ hε]; linarith
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have h1 := (hid.mul ih).mono (by norm_num : (0 : ℝ) + 1 ≤ 1)
    refine (congrArg (ExpTypeLE 1) ?_).mp h1
    funext z; rw [pow_succ]; ring

/-- Sums over the zeros of `z D(z)`. -/
lemma contour (h : Sol k E W g) {N : ℂ → ℂ} (hN : Differentiable ℂ N) {C : ℝ} (hNb : ∀ᶠ ρ : ℝ in atTop, ∀ z : ℂ, ‖z‖ = ρ →
      ‖z ^ k * N z‖ ≤ C * Real.exp |z.im|) :
    ∃ (r : ℕ → ℝ) (Z : ℕ → Finset ℂ), Tendsto r atTop atTop ∧ (∀ m z, z ∈ Z m ↔ ‖z‖ < r m ∧ D k g z = 0) ∧
      Tendsto (fun m => N 0 / k + ∑ z ∈ Z m, N z / (z * deriv (D k g) z)) atTop (𝓝 0) := by
  obtain ⟨R, K, r₁, _, hR, hK, hr₁, _, _, hb1, _⟩ := asymptotics h.hk h.monic h.deg h.E0 h.diff h.even h.one h.id
  have hDd := D_diff k h.diff
  let M : ℂ → ℂ := fun z => z * D k g z
  have hM : Differentiable ℂ M := differentiable_id.mul hDd
  have hMd : ∀ z, deriv M z = D k g z + z * deriv (D k g) z := fun z => by
    have e : HasDerivAt M (1 * D k g z + z * deriv (D k g) z) z := (hasDerivAt_id z).mul (hDd z).hasDerivAt
    rw [e.deriv, one_mul]
  have hs : ∀ z, M z = 0 → deriv M z ≠ 0 := by
    intro z hz
    rw [hMd]
    rcases mul_eq_zero.mp hz with h1 | h1
    · subst h1; rw [h.D_zero, zero_mul, add_zero]; exact h.kc
    · obtain ⟨h2, _, _, _, h3, _⟩ := h.at_D h1
      rw [h1, zero_add]; exact mul_ne_zero h2 h3
  have hfin := fun m => finite_zeros hDd (fun z hz => (h.at_D hz).2.2.2.2.1) (r₁ m)
  have hfinM := fun m => finite_zeros hM hs (r₁ m)
  have hlim := residue_limit hN hM hs hr₁ (C := C * K) (by
    filter_upwards [hb1, hr₁.eventually hNb, hr₁.eventually_gt_atTop 0] with m hm hn hr0 z hz
    have hzp : 0 < ‖z‖ := by rw [hz]; exact hr0
    have hzn : z ≠ 0 := norm_pos_iff.mp hzp
    have e1 := hm z hz
    change _ ≤ K * ‖z ^ (k - 1) * D k g z‖ at e1
    have e2 := hn z hz
    have hexp := Real.exp_pos |z.im|
    have hDz : D k g z ≠ 0 := by
      intro h0; rw [h0, mul_zero, norm_zero, mul_zero] at e1; linarith
    refine ⟨mul_ne_zero hzn hDz, ?_⟩
    have hC : 0 ≤ C := by
      by_contra hc
      push Not at hc
      have := (norm_nonneg _).trans e2
      nlinarith
    rw [norm_mul, norm_pow] at e1 e2
    have e4 : ‖z‖ ^ k = ‖z‖ ^ (k - 1) * ‖z‖ := by rw [← pow_succ, Nat.sub_add_cancel h.hk]
    have hp : 0 < ‖z‖ ^ (k - 1) := by positivity
    have hDp : 0 < ‖D k g z‖ := norm_pos_iff.mpr hDz
    rw [← hz]
    simp only [M]
    rw [norm_div, norm_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    refine le_of_mul_le_mul_left ?_ hp
    calc ‖z‖ ^ (k - 1) * (‖N z‖ * ‖z‖ ^ 2) = (‖z‖ ^ k * ‖N z‖) * ‖z‖ := by rw [e4]; ring
      _ ≤ (C * Real.exp |z.im|) * ‖z‖ := by gcongr
      _ ≤ (C * (K * (‖z‖ ^ (k - 1) * ‖D k g z‖))) * ‖z‖ := by gcongr
      _ = _ := by ring) (fun m => (hfinM m).toFinset) (fun m z => by simp)
  refine ⟨r₁, fun m => (hfin m).toFinset, hr₁, fun m z => by simp, hlim.congr' ?_⟩
  filter_upwards [hr₁.eventually_gt_atTop 0] with m hr0
  have hZeq : (hfinM m).toFinset = insert 0 (hfin m).toFinset := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_insert, M, mul_eq_zero]
    constructor
    · rintro ⟨a, b | b⟩
      · exact Or.inl b
      · exact Or.inr ⟨a, b⟩
    · rintro (b | ⟨a, b⟩)
      · subst b; exact ⟨by simpa using hr0, Or.inl rfl⟩
      · exact ⟨a, Or.inr b⟩
  have h0Z : (0 : ℂ) ∉ (hfin m).toFinset := by
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_and]
    intro _ h1; exact (h.at_D h1).1 rfl
  rw [hZeq, Finset.sum_insert h0Z, hMd 0, h.D_zero, zero_mul, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' : D k g z = 0 := by simpa using (Set.Finite.mem_toFinset _ |>.mp hz).2
  rw [hMd, hz', zero_add]

/-- The value of a residue. -/
lemma residue_value (h : Sol k E W g) {p : ℝ} (hp : D k g p = 0) (y : ℝ) (hy : |p| ^ k * |y| < E) :
    ∃ c : ℝ, c < 0 ∧ ((g p - y) / (p * deriv (D k g) p) : ℂ) = c := by
  obtain ⟨p0, hg0, h1, h2, h3, _⟩ := h.at_D hp
  have hW := h.W_pos hp
  have hp0 : p ≠ 0 := by exact_mod_cast p0
  set γ : ℝ := (g p).re with hγ
  have hgr : g p = (γ : ℂ) := h.greal p
  have hγ0 : γ ≠ 0 := by intro h4; rw [hgr, h4] at hg0; exact hg0 rfl
  rw [hgr] at h1 h2 ⊢
  rw [← Complex.ofReal_pow, evalC_ofReal] at h2
  have h1' : p ^ (2 * k) * γ ^ 2 = E ^ 2 := by exact_mod_cast h1
  have hEγ : |p| ^ k * |γ| = E := by
    refine (sq_eq_sq₀ (by positivity) h.E0.le).mp ?_
    rw [mul_pow, sq_abs, ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]; exact h1'
  have hlt : |y| < |γ| := by
    rw [← hEγ] at hy; exact lt_of_mul_lt_mul_left hy (by positivity)
  have hq : 0 < 1 - y / γ := by
    have : |y / γ| < 1 := by rw [abs_div, div_lt_one (abs_pos.mpr hγ0)]; exact hlt
    linarith [(abs_lt.mp this).2]
  have hpp : 0 < p ^ (2 * k) := by rw [pow_mul]; positivity
  refine ⟨-(W.eval (p ^ 2) / p ^ (2 * k) * (1 - y / γ)), neg_neg_of_pos (mul_pos (div_pos hW hpp) hq), ?_⟩
  have hWc : ((W.eval (p ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ0
  have hpk : (p : ℂ) ^ (2 * k) = p ^ (2 * k - 1) * p := by rw [← pow_succ]; congr 1; have := h.hk; omega
  have hppc : (p : ℂ) ^ (2 * k - 1) ≠ 0 := pow_ne_zero _ p0
  rw [div_eq_iff (mul_ne_zero p0 h3)]
  push_cast
  rw [hpk]
  field_simp
  linear_combination ((γ : ℂ) - y) * h2

/-- **Theorem 4.2(1), main part.** -/
theorem selection_core (h : Sol k E W g) (hr : ∀ z, g z = 0 → z.im = 0) : IsExtremal k .class1 g ∧ E = limitConst k .class1 := by
  have hcl : LimitClass1 g := ⟨h.type_one, h.even, h.real, h.one⟩
  have hbd : ∀ x : ℝ, |x| ^ (k : ℝ) * ‖g x‖ ≤ E := fun x => by
    refine le_of_sq_le_sq ?_ h.E0.le
    have h1 : ‖g x‖ = |(g x).re| := by rw [h.greal x, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs]
    rw [Real.rpow_natCast, h1, ← abs_pow, ← abs_mul, sq_abs]
    exact h.bound_real x
  have hle : limitConst k .class1 ≤ E := by
    refine csInf_le ⟨0, ?_⟩ ⟨g, hcl, hbd⟩
    rintro S ⟨f, _, hS⟩
    exact le_trans (by positivity) (hS 0)
  suffices hE : E = limitConst k .class1 from ⟨⟨hcl, fun x => (hbd x).trans hE.le⟩, hE⟩
  by_contra hne
  have hlt : limitConst k .class1 < E := lt_of_le_of_ne hle (Ne.symm hne)
  obtain ⟨g₀, hg₀, _, _⟩ := extremal_class1 h.k0
  -- `D` has a zero
  obtain ⟨R, K, _, _, hR, hK, _, _, hb, _, _⟩ := asymptotics h.hk h.monic h.deg h.E0 h.diff h.even h.one h.id
  have hgb : ∀ᶠ ρ : ℝ in atTop, ∀ z : ℂ, ‖z‖ = ρ → ‖z ^ k * g z‖ ≤ K * Real.exp |z.im| := by
    filter_upwards [eventually_gt_atTop R] with ρ hρ z hz
    exact (hb z (by rw [hz]; exact hρ)).1
  have hex : ∃ p, D k g p = 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨r, Z, _, hZ, hl⟩ := h.contour h.diff hgb
    have h1 : ∀ m, Z m = ∅ := fun m => Finset.eq_empty_of_forall_notMem fun z hz => hno z ((hZ m z).mp hz).2
    simp only [h1, Finset.sum_empty, add_zero, h.one] at hl
    have := tendsto_nhds_unique hl tendsto_const_nhds
    exact (one_div_ne_zero h.kc) this.symm
  obtain ⟨p, hp⟩ := hex
  -- the function `g - g₀`
  have hG := pow_mul_type k hg₀.1.type
  have hGb : ∀ z : ℂ, ‖z ^ k * g₀ z‖ ≤ limitConst k .class1 * Real.exp |z.im| := fun z => by
    have h1 := ExpTypeLE.norm_le zero_le_one hG (M := limitConst k .class1) (fun x => by
      have := hg₀.2 x
      rw [Real.rpow_natCast] at this
      rwa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]) z
    rwa [one_mul] at h1
  obtain ⟨r, Z, hrt, hZ, hl⟩ := h.contour (N := fun z => g z - g₀ z) (h.diff.sub hg₀.1.type.diff) (C := K + limitConst k .class1) (by
    filter_upwards [hgb] with ρ hρ z hz
    have h1 : z ^ k * (g z - g₀ z) = z ^ k * g z - z ^ k * g₀ z := by ring
    rw [h1, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hρ z hz) (hGb z)))
  have hterm : ∀ z, D k g z = 0 → ∃ c : ℝ, c < 0 ∧ (g z - g₀ z) / (z * deriv (D k g) z) = c := by
    intro z hz
    have hzr : z = ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [h.D_real_zeros hr hz]
    rw [hzr] at hz ⊢
    have h1 : g₀ ((z.re : ℝ) : ℂ) = (((g₀ (z.re : ℝ)).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hg₀.1.real]
    rw [h1]
    refine h.residue_value hz _ (lt_of_le_of_lt ?_ hlt)
    have h2 := hg₀.2 z.re
    rwa [Real.rpow_natCast, h1, Complex.norm_real, Real.norm_eq_abs] at h2
  have hre : Tendsto (fun m => (∑ z ∈ Z m, (g z - g₀ z) / (z * deriv (D k g) z)).re) atTop (𝓝 0) := by
    have h1 := (Complex.continuous_re.tendsto _).comp hl
    have h2 : g 0 - g₀ 0 = 0 := by rw [h.one, hg₀.1.one, sub_self]
    simp only [h2, zero_div, zero_add] at h1
    exact h1
  obtain ⟨c, hc, hcp⟩ := hterm p hp
  have h3 : (0 : ℝ) ≤ c := by
    refine le_of_tendsto hre ?_
    filter_upwards [hrt.eventually_gt_atTop ‖p‖] with m hm
    have hpZ : p ∈ Z m := (hZ m p).mpr ⟨hm, hp⟩
    rw [Complex.re_sum, ← Finset.add_sum_erase _ _ hpZ, hcp, Complex.ofReal_re]
    have : ∑ z ∈ (Z m).erase p, ((g z - g₀ z) / (z * deriv (D k g) z)).re ≤ 0 := Finset.sum_nonpos fun z hz => by
      obtain ⟨c', hc', e⟩ := hterm z ((hZ m z).mp (Finset.mem_of_mem_erase hz)).2
      rw [e, Complex.ofReal_re]; exact hc'.le
    linarith
  linarith

end Sol

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.Sol.selection_core
