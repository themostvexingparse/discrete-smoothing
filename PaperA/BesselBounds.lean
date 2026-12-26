import PaperA.BesselFinite
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Bessel

/-!
# Theorem 4.3: bounds by Bessel functions
-/

open Filter Topology Set

namespace DiscreteSmoothing.Limit

/-- `A(a) = 2^a Γ(a + 1/2)/√π`. -/
noncomputable def besselA (a : ℝ) : ℝ := 2 ^ a * Real.Gamma (a + 1 / 2) / Real.sqrt Real.pi

lemma lam_tendsto {a : ℝ} : Tendsto (lam a) atTop atTop := by
  have hc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact (hc.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _ hc)).const_mul_atTop (by norm_num)

lemma inv_n : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- `λ_n^{a/2} |P_n(1)| → A(a)`. -/
lemma A_limit {a : ℝ} (ha : 0 < a) : Tendsto (fun n : ℕ => lam a n ^ (a / 2) * |(BP a n).eval 1|) atTop (𝓝 (besselA a)) := by
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h1 := (Real.GammaSeq_tendsto_Gamma (a + 1 / 2)).div (Real.GammaSeq_tendsto_Gamma (1 / 2)) (by rw [Real.Gamma_one_half_eq]; exact hsp)
  rw [Real.Gamma_one_half_eq] at h1
  have h2 : Tendsto (fun n : ℕ => (4 * (1 + a * ((n : ℝ))⁻¹)) ^ (a / 2)) atTop (𝓝 (2 ^ a)) := by
    have h3 : Tendsto (fun n : ℕ => 4 * (1 + a * ((n : ℝ))⁻¹)) atTop (𝓝 4) := by
      have := ((inv_n.const_mul a).const_add 1).const_mul 4; simpa using this
    have h4 := h3.rpow_const (p := a / 2) (Or.inl (by norm_num))
    have h5 : (4 : ℝ) ^ (a / 2) = 2 ^ a := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rwa [h5] at h4
  have h6 : Tendsto (fun n : ℕ => (1 + (a + 1 / 2) * ((n : ℝ))⁻¹) / (1 + 1 / 2 * ((n : ℝ))⁻¹)) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => (1 + (a + 1 / 2) * ((n : ℝ))⁻¹) / (1 + 1 / 2 * ((n : ℝ))⁻¹)) atTop (𝓝 ((1 + (a + 1 / 2) * 0) / (1 + 1 / 2 * 0))) :=
      ((inv_n.const_mul (a + 1 / 2)).const_add 1).div ((inv_n.const_mul (1 / 2)).const_add 1) (by norm_num)
    simpa using this
  have h7 := (h2.mul h1).mul h6
  have e : 2 ^ a * (Real.Gamma (a + 1 / 2) / Real.sqrt Real.pi) * 1 = besselA a := by unfold besselA; ring
  rw [e] at h7
  refine h7.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Pi.div_apply]
  rw [BP_one ha, Real.GammaSeq, Real.GammaSeq, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_div_distrib]
  have h8 : lam a n ^ (a / 2) = (4 * (1 + a * ((n : ℝ))⁻¹)) ^ (a / 2) * (n : ℝ) ^ a := by
    have h9 : (n : ℝ) ^ a = ((n : ℝ) ^ (2 : ℝ)) ^ (a / 2) := by rw [← Real.rpow_mul hn'.le]; congr 1; ring
    rw [h9, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; unfold lam; rw [Real.rpow_two]; field_simp
  rw [h8, Real.rpow_add hn']
  have p1 : ∏ i ∈ Finset.range n, (a + 1 / 2 + (i : ℝ)) ≠ 0 := (Finset.prod_pos fun i _ => by positivity).ne'
  have p2 : ∏ i ∈ Finset.range n, (1 / 2 + (i : ℝ)) ≠ 0 := (Finset.prod_pos fun i _ => by positivity).ne'
  have p3 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have p4 : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
  have p5 : a + 1 / 2 + (n : ℝ) ≠ 0 := by positivity
  have p6 : 1 / 2 + (n : ℝ) ≠ 0 := by positivity
  have p7 : (1 + (a + 1 / 2) * ((n : ℝ))⁻¹) / (1 + 1 / 2 * ((n : ℝ))⁻¹) = (a + 1 / 2 + n) / (1 / 2 + n) := by field_simp; ring
  rw [p7]
  generalize ∏ i ∈ Finset.range n, (a + 1 / 2 + (i : ℝ)) = X at *
  generalize ∏ i ∈ Finset.range n, (1 / 2 + (i : ℝ)) = Y at *
  field_simp

/-- `λ_n^{a/2} min max → E₁(a)`. -/
lemma E_limit {a : ℝ} (ha : 0 < a) : Tendsto (fun n : ℕ => lam a n ^ (a / 2) * polyConst (a / 2) n) atTop (𝓝 (limitConst a .class1)) := by
  have h1 : Tendsto (fun n : ℕ => ((1 + a * ((n : ℝ))⁻¹) / (1 + ((n : ℝ))⁻¹) ^ 2) ^ (a / 2)) atTop (𝓝 1) := by
    have h2 := ((inv_n.const_mul a).const_add 1).div ((inv_n.const_add 1).pow 2) (by norm_num)
    have h3 := h2.rpow_const (p := a / 2) (Or.inl (by norm_num))
    simpa using h3
  have h4 := h1.mul (scaled_const_tendsto ha)
  rw [one_mul] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← mul_assoc]
  congr 1
  have h5 : (2 * ((n : ℝ) + 1)) ^ a = ((2 * ((n : ℝ) + 1)) ^ (2 : ℝ)) ^ (a / 2) := by rw [← Real.rpow_mul (by positivity)]; congr 1; ring
  rw [h5, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1; unfold lam; rw [Real.rpow_two]; field_simp; norm_num

/-- The first peaks converge. -/
lemma t0_limit {a : ℝ} (ha : 0 < a) {s₀ : ℝ} (h0 : 0 < s₀) (hpos : ∀ s, 0 ≤ s → s < s₀ → 0 < GG a s) (hneg : ∀ᶠ s in 𝓝[>] s₀, GG a s < 0)
    {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n) (hz : ∀ᶠ n in atTop, (critPoly (a / 2) (BP a n)).eval (τ n) = 0)
    (hp : ∀ n x, 0 ≤ x → x < τ n → x < 1 → 0 < (critPoly (a / 2) (BP a n)).eval x) :
    Tendsto (fun n => lam a n * τ n) atTop (𝓝 s₀) := by
  have hl : ∀ᶠ n in atTop, 0 < lam a n := lam_tendsto.eventually_gt_atTop 0
  refine tendsto_order.mpr ⟨fun u hu => ?_, fun u hu => ?_⟩
  · set v := max u 0 with hv
    have hv0 : 0 ≤ v := le_max_right _ _
    have hvs : v < s₀ := max_lt hu h0
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hv0) (GG_cont ha).continuousOn
    have hμ : 0 < GG a m := hpos m hm.1 (hm.2.trans_lt hvs)
    filter_upwards [D_uniform ha hv0 hμ, hl, hz] with n hn hln hzn
    by_contra hcon
    push Not at hcon
    have hmem : lam a n * τ n ∈ Icc 0 v := ⟨(mul_pos hln (hτ0 n)).le, hcon.trans (le_max_left _ _)⟩
    have h1 := hn _ hmem
    rw [mul_div_cancel_left₀ _ hln.ne'] at h1
    change |(critPoly (a / 2) (BP a n)).eval (τ n) - _| < _ at h1
    rw [hzn, zero_sub, abs_neg] at h1
    have h2 : GG a m ≤ GG a (lam a n * τ n) := hmin hmem
    linarith [le_abs_self (GG a (lam a n * τ n))]
  · obtain ⟨v, hvn, hv⟩ := (hneg.and (Ioo_mem_nhdsGT hu)).exists
    have hv0 : 0 ≤ v := (h0.trans hv.1).le
    filter_upwards [D_uniform ha hv0 (neg_pos.mpr hvn), hl, lam_tendsto.eventually_gt_atTop v] with n hn hln hvl
    refine lt_of_le_of_lt ?_ hv.2
    by_contra hcon
    push Not at hcon
    have h1 := hn v ⟨hv0, le_rfl⟩
    have h2 := hp n (v / lam a n) (div_nonneg hv0 hln.le) (by rw [div_lt_iff₀ hln, mul_comm]; exact hcon) (by rw [div_lt_one hln]; exact hvl)
    have h3 := (abs_lt.mp h1).2
    change (critPoly (a / 2) (BP a n)).eval (v / lam a n) - _ < _ at h3
    linarith

/-- The first peak heights converge. -/
lemma h0_limit {a : ℝ} (ha : 0 < a) {s₀ : ℝ} (h0 : 0 < s₀) {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n) (hlim : Tendsto (fun n => lam a n * τ n) atTop (𝓝 s₀)) :
    Tendsto (fun n => lam a n ^ (a / 2) * (τ n ^ (a / 2) * |(BP a n).eval (τ n)|)) atTop (𝓝 (s₀ ^ (a / 2) * |FF a s₀|)) := by
  have hl : ∀ᶠ n in atTop, 0 < lam a n := lam_tendsto.eventually_gt_atTop 0
  have h1 : Tendsto (fun n => (BP a n).eval (τ n) - FF a (lam a n * τ n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [P_uniform ha (by linarith : 0 ≤ s₀ + 1) hδ, hl, hlim.eventually_lt_const (lt_add_one s₀)] with n hn hln hs
    have h2 := hn _ ⟨(mul_pos hln (hτ0 n)).le, hs.le⟩
    rw [mul_div_cancel_left₀ _ hln.ne'] at h2
    rw [Real.dist_eq, sub_zero]; exact h2
  have h3 := h1.add (((FF_cont ha).tendsto s₀).comp hlim)
  rw [zero_add] at h3
  have h4 := (hlim.rpow_const (p := a / 2) (Or.inl h0.ne')).mul h3.abs
  refine h4.congr' ?_
  filter_upwards [hl] with n hln
  simp only [Function.comp]
  rw [Real.mul_rpow hln.le (hτ0 n).le, sub_add_cancel]; ring

/-- The energy of the limit function is at least `A(a)²`, `a ≥ 1`. -/
lemma limit_energy {a : ℝ} (ha : 1 ≤ a) {s : ℝ} (hs0 : 0 < s) (hs : a * (a - 1) < s) : besselA a ^ 2 ≤ En a 0 1 (FF a) (GG a) s := by
  have ha0 : 0 < a := one_pos.trans_le ha
  have hl : ∀ᶠ n in atTop, 0 < lam a n := lam_tendsto.eventually_gt_atTop 0
  have hP : Tendsto (fun n => (BP a n).eval (s / lam a n)) atTop (𝓝 (FF a s)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [P_uniform ha0 hs0.le hδ] with n hn
    rw [Real.dist_eq]; exact hn s ⟨hs0.le, le_rfl⟩
  have hD : Tendsto (fun n => (critPoly (a / 2) (BP a n)).eval (s / lam a n)) atTop (𝓝 (GG a s)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [D_uniform ha0 hs0.le hδ] with n hn
    rw [Real.dist_eq]; exact hn s ⟨hs0.le, le_rfl⟩
  have hli : Tendsto (fun n => (lam a n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp lam_tendsto
  have hν : Tendsto (fun n : ℕ => (1 + a ^ 2 * (lam a n)⁻¹) * s - a * (a - 1)) atTop (𝓝 (1 * s - a * (a - 1))) := by
    have := (((hli.const_mul (a ^ 2)).const_add 1).mul_const s).sub_const (a * (a - 1)); simpa using this
  have hε : Tendsto (fun n : ℕ => 4 * (1 - s * (lam a n)⁻¹)) atTop (𝓝 (4 * (1 - 0 * s))) := by
    have := ((hli.const_mul s).const_sub 1).const_mul 4; simpa using this
  have hE := ((hP.pow 2).add ((hε.mul (hD.pow 2)).div hν (by linarith))).const_mul (s ^ a)
  refine le_of_tendsto_of_tendsto ((A_limit ha0).pow 2) hE ?_
  filter_upwards [hl, lam_tendsto.eventually_gt_atTop s, eventually_ge_atTop 1] with n hln hsl hn1
  have hτ : 0 < s / lam a n := div_pos hs0 hln
  have hν' : (2 * (n : ℝ) + a) ^ 2 = lam a n * (1 + a ^ 2 * (lam a n)⁻¹) := by rw [mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ hln.ne']; unfold lam; ring
  have hν2 : (2 * (n : ℝ) + a) ^ 2 * (s / lam a n) = (1 + a ^ 2 * (lam a n)⁻¹) * s := by rw [hν']; field_simp
  have hq : a * (a - 1) < (2 * n + a) ^ 2 * (s / lam a n) := by
    rw [hν2]
    have : 0 ≤ a ^ 2 * (lam a n)⁻¹ * s := by positivity
    nlinarith
  have h1 := Efin_anti ha0 hτ hq ha ⟨le_rfl, (by rw [div_le_one hln]; exact hsl.le)⟩ ⟨(by rw [div_le_one hln]; exact hsl.le), le_rfl⟩
    (by rw [div_le_one hln]; exact hsl.le)
  rw [Efin_one] at h1
  have h2 : (lam a n ^ (a / 2)) ^ 2 = lam a n ^ a := by rw [pow_two, ← Real.rpow_add hln]; congr 1; ring
  rw [mul_pow, h2]
  refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hln.le _)).trans (le_of_eq ?_)
  unfold Efin En
  rw [hν2, ← mul_assoc, ← Real.mul_rpow hln.le hτ.le, mul_div_cancel₀ _ hln.ne']
  congr 2
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply]
  rw [div_eq_mul_inv s]; ring

/-- The first peak is higher than `A(a)`, `a > 1`. -/
lemma first_gt {a : ℝ} (ha : 1 < a) {s₀ : ℝ} (h0 : 0 < s₀) (hz : GG a s₀ = 0) (hc : a * (a - 1) < s₀) (hneg : ∀ᶠ s in 𝓝[>] s₀, GG a s < 0) :
    besselA a < s₀ ^ (a / 2) * |FF a s₀| := by
  have ha0 : 0 < a := one_pos.trans ha
  obtain ⟨u, hu, hu'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hneg
  have hu0 : s₀ < u := hu
  set v := (s₀ + u) / 2 with hv
  have hv1 : s₀ < v := by rw [hv]; linarith
  have hv2 : v < u := by rw [hv]; linarith
  have hd : ∀ s ∈ Icc s₀ v, HasDerivAt (En a 0 1 (FF a) (GG a))
      (-(4 * (a * (a - 1)) * (1 - 0 * s) * s ^ (a - 1) * GG a s ^ 2 / (1 * s - a * (a - 1)) ^ 2)) s := fun s hs =>
    En_deriv (FG_sys ha0 (h0.trans_le hs.1)) (h0.trans_le hs.1) (by norm_num) (by linarith [hs.1])
  have h1 : StrictAntiOn (En a 0 1 (FF a) (GG a)) (Icc s₀ v) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hd s (Ioo_subset_Icc_self hs)).deriv, neg_lt_zero]
    have h2 : GG a s < 0 := hu' ⟨hs.1, hs.2.trans hv2⟩
    have h3 : 0 < a * (a - 1) := mul_pos ha0 (by linarith)
    have h4 := Real.rpow_pos_of_pos (h0.trans hs.1) (a - 1)
    have h5 : 0 < GG a s ^ 2 := sq_pos_iff.mpr h2.ne
    have h6 : 0 < 1 * s - a * (a - 1) := by linarith [hs.1]
    have h7 : (0 : ℝ) < 1 - 0 * s := by norm_num
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) h3) h7) h4) h5) (pow_pos h6 2)
  have h2 := h1 ⟨le_rfl, hv1.le⟩ ⟨hv1.le, le_rfl⟩ hv1
  rw [En_crit hz h0] at h2
  have h3 := (limit_energy ha.le (h0.trans hv1) (hc.trans hv1)).trans_lt h2
  exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (Real.rpow_nonneg h0.le _) (abs_nonneg _)) h3

/-- **Theorem 4.3 in terms of `F`.** -/
theorem bounds_F {a : ℝ} (ha : 0 < a) {s₀ : ℝ} (h0 : 0 < s₀) (hz : GG a s₀ = 0) (hpos : ∀ s, 0 ≤ s → s < s₀ → 0 < GG a s)
    (hc : a * (a - 1) < s₀) (hneg : ∀ᶠ s in 𝓝[>] s₀, GG a s < 0) :
    (1 < a → besselA a < limitConst a .class1 ∧ limitConst a .class1 ≤ s₀ ^ (a / 2) * |FF a s₀|) ∧
      (a < 1 → s₀ ^ (a / 2) * |FF a s₀| ≤ limitConst a .class1 ∧ limitConst a .class1 ≤ besselA a) := by
  choose t ht ht0 htl hz1 hz2 hsg hp using fun n => BP_peaks ha n
  have hE := E_limit ha
  have hA := A_limit ha
  have hl : ∀ᶠ n in atTop, 0 < lam a n := lam_tendsto.eventually_gt_atTop 0
  have hτ := t0_limit ha h0 hpos hneg ht0 (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact hz1 (m + 1) 0) hp
  have hB := h0_limit ha h0 ht0 hτ
  constructor
  · intro h1
    have hq : ∀ᶠ n : ℕ in atTop, a * (a - 1) < (2 * n + a) ^ 2 * t n 0 := by
      filter_upwards [hτ.eventually_const_lt hc] with n hn
      refine hn.trans_le (mul_le_mul_of_nonneg_right ?_ (ht0 n).le)
      unfold lam; nlinarith [sq_nonneg a]
    refine ⟨?_, le_of_tendsto_of_tendsto hE hB ?_⟩
    · have hBA := first_gt h1 h0 hz hc hneg
      have hEp := limitConst_pos ha .class1
      have hs := Real.rpow_pos_of_pos h0 (a / 2)
      have hσ : Tendsto (fun n => ((lam a n * t n 0) ^ (a / 2))⁻¹) atTop (𝓝 ((s₀ ^ (a / 2))⁻¹)) :=
        (hτ.rpow_const (Or.inl h0.ne')).inv₀ hs.ne'
      have h2 := hA.add (hE.mul ((hB.sub hA).mul hσ))
      have h3 : besselA a + limitConst a .class1 * ((s₀ ^ (a / 2) * |FF a s₀| - besselA a) * (s₀ ^ (a / 2))⁻¹) ≤ limitConst a .class1 := by
        refine le_of_tendsto_of_tendsto h2 hE ?_
        filter_upwards [hq, hl] with n hn hln
        have h4 := (finite_ge h1.le (ht n) (ht0 n) (htl n) (hz1 n) (hz2 n) (hsg n) hn).2
        have hlp := Real.rpow_pos_of_pos hln (a / 2)
        have h5 := mul_le_mul_of_nonneg_left h4 hlp.le
        refine le_trans (le_of_eq ?_) h5
        have := (Real.rpow_pos_of_pos (ht0 n) (a / 2)).ne'
        have := hlp.ne'
        rw [Real.mul_rpow hln.le (ht0 n).le]; field_simp
      have h6 : 0 < limitConst a .class1 * ((s₀ ^ (a / 2) * |FF a s₀| - besselA a) * (s₀ ^ (a / 2))⁻¹) :=
        mul_pos hEp (mul_pos (sub_pos.mpr hBA) (inv_pos.mpr hs))
      linarith
    · filter_upwards [hq, hl] with n hn hln
      exact mul_le_mul_of_nonneg_left (finite_ge h1.le (ht n) (ht0 n) (htl n) (hz1 n) (hz2 n) (hsg n) hn).1 (Real.rpow_nonneg hln.le _)
  · intro h1
    refine ⟨le_of_tendsto_of_tendsto hB hE ?_, le_of_tendsto_of_tendsto hE hA ?_⟩
    · filter_upwards [hl] with n hln
      exact mul_le_mul_of_nonneg_left (finite_le ha h1.le (ht n) (ht0 n) (htl n) (hz1 n) (hz2 n) (hsg n)).1 (Real.rpow_nonneg hln.le _)
    · filter_upwards [hl] with n hln
      exact mul_le_mul_of_nonneg_left (finite_le ha h1.le (ht n) (ht0 n) (htl n) (hz1 n) (hz2 n) (hsg n)).2 (Real.rpow_nonneg hln.le _)

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.bounds_F
